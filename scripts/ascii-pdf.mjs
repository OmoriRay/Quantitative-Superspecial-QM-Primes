// Re-encode the Flate streams emitted by Tectonic's xdvipdfmx PDF 1.5 writer.
// Object-stream offsets are internal to the decoded data and stay unchanged.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { deflateSync, inflateSync } from 'node:zlib';

function encode(bytes) {
  const input = bytes.toString('latin1');
  const header = /^%PDF-1\.5\n%[^\n]+\n/.exec(input);
  assert(header, 'Expected an xdvipdfmx PDF 1.5 header');
  const trailer = /startxref\n(\d+)\n%%EOF\n?$/.exec(input);
  assert(trailer, 'Missing PDF trailer');
  const xref = Number(trailer[1]);
  const offsets = new Map();
  let output = '%PDF-1.5\n%ASCII\n';
  let pos = header[0].length;
  const object = /\d+ 0 obj\n<<[^]*?\/Filter\/FlateDecode\/Length (\d+)>>\nstream\n/y;
  const end = '\nendstream\nendobj\n';
  while (pos < trailer.index) {
    offsets.set(pos, output.length);
    object.lastIndex = pos;
    const match = object.exec(input);
    assert(match && !match[0].includes('endobj'), 'Unsupported PDF object at ' + pos);
    const start = object.lastIndex;
    let data = bytes.subarray(start, start + Number(match[1]));
    const next = start + data.length;
    assert(input.startsWith(end, next), 'Invalid stream length');
    if (pos === xref) {
      assert.equal(next + end.length, trailer.index);
      assert(match[0].includes('/Type/XRef') && !match[0].includes('/Index'));
      const [, size, width] = /\/Size (\d+)\/W\[1 (\d+) 2\]/.exec(match[0]).map(Number);
      const table = inflateSync(data);
      assert.equal(table.length, size * (width + 3));
      for (let i = 0; i < table.length; i += width + 3) {
        if (table[i] !== 1) continue;
        const address = offsets.get(table.readUIntBE(i + 1, width));
        assert.ok(Number.isInteger(address), 'Unknown cross-reference offset');
        table.writeUIntBE(address, i + 1, width);
      }
      data = deflateSync(table);
    }
    const hex = data.toString('hex').match(/.{1,96}/g).join('\n') + '>';
    output += match[0].replace('/Filter/FlateDecode', '/Filter[/ASCIIHexDecode/FlateDecode]')
      .replace(/\/Length \d+/, '/Length ' + hex.length) + hex + end;
    pos = next + end.length;
  }
  assert(offsets.has(xref));
  output += 'startxref\n' + offsets.get(xref) + '\n%%EOF\n';
  assert.doesNotMatch(output, /[^\t\n\r\x20-\x7e]/);
  return output;
}

// Compare the entire files before changing the two fixed-width trailer IDs.
// The ID depends on the output name even with a fixed SOURCE_DATE_EPOCH.
const editions = ['main', 'tlms-submission'].map(name => {
  const path = new URL('../paper/' + name + '.pdf', import.meta.url);
  const bytes = readFileSync(path);
  const pdf = bytes.subarray(0, 16).toString('latin1') === '%PDF-1.5\n%ASCII\n'
    ? bytes.toString('latin1') : encode(bytes);
  const trailer = /\/Type\/XRef\/ID\[<([0-9a-f]{32})><\1>\]/g;
  assert.equal([...pdf.matchAll(trailer)].length, 1, 'Unexpected trailer ID in ' + name);
  const blank = pdf.replace(trailer, '/Type/XRef/ID[<' + '0'.repeat(32) + '><' + '0'.repeat(32) + '>]');
  return { path, blank };
});
const [{ blank }, other] = editions;
assert(blank === other.blank, 'PDF editions differ outside the trailer IDs');
const id = createHash('sha256').update(blank, 'ascii').digest('hex').slice(0, 32);
const normalized = blank.replace(/\/Type\/XRef\/ID\[<0{32}><0{32}>\]/, '/Type/XRef/ID[<' + id + '><' + id + '>]');
for (const { path } of editions) writeFileSync(path, normalized, 'ascii');
console.log('ASCII PDF editions identical after trailer ID normalization');
