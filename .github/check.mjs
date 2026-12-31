import assert from 'node:assert/strict';
import { closeSync, existsSync, lstatSync, openSync, readdirSync, readFileSync, unlinkSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { inflateSync } from 'node:zlib';
import { execFileSync } from 'node:child_process';

process.chdir(fileURLToPath(new URL('../', import.meta.url)));
const read = path => readFileSync(path, 'latin1');
const title = 'Quantitative Superspecial Primes for QM Surfaces of Discriminant Six';
const url = 'https://github.com/OmoriRay/Quantitative-Superspecial-QM-Primes';
const version = '3.0.0';
const iso = '2026-12-31';
const date = 'December 31, 2026';
const author = 'omoriray';
const release = 'Preprint v' + version + ', ' + date + '.';
const editions = ['paper/main', 'paper/tlms-submission'];
const ascii = (data, path) => assert.doesNotMatch(data, /[^\t\n\r\x20-\x7e]/, path + ' has non-ASCII or control bytes');

// Capture output with a file descriptor on runners without child-process pipes.
function capture(command, args) {
  const tmp = 'paper/check-' + process.pid + '.log';
  const fd = openSync(tmp, 'wx');
  try {
    execFileSync(command, args, { stdio: ['ignore', fd, 'inherit'] });
    return read(tmp);
  } finally {
    closeSync(fd);
    unlinkSync(tmp);
  }
}

// The ownership exception applies only to this checkout and these read operations.
function git(...args) {
  return capture('git', ['-c', 'safe.directory=' + process.cwd().replaceAll('\\', '/'), ...args]);
}

function publicFiles() {
  // Git wildmatch works on bytes. Reserve just the named local draft directory
  // and detect unrelated root directories that would match its six-byte glob.
  const drafts = '\u8349\u7a3f';
  for (const entry of readdirSync('.', { withFileTypes: true })) {
    if (entry.isDirectory() && /^[^\x20-\x7e]{6}$/.test(Buffer.from(entry.name).toString('latin1'))) {
      assert.equal(entry.name, drafts, 'Unexpected non-ASCII root directory');
    }
  }
  const files = git('ls-files', '-z', '--cached', '--others', '--exclude-standard').split('\0').filter(Boolean);
  for (const path of files) {
    assert.match(path, /^[\x20-\x7e]+$/, 'Non-ASCII filename ' + path);
    assert(lstatSync(path).isFile(), 'Expected a regular file at ' + path);
    ascii(read(path), path);
  }
  const required = ['LICENSE', '.gitignore', '.gitattributes', '.github/check.mjs',
    '.github/workflows/ci.yml', '.github/fonts.conf', '.zenodo.json', 'CITATION.cff',
    'README.md', 'scripts/verify_certificates.py', 'scripts/round1_probe.py',
    'scripts/ascii-pdf.mjs', ...editions.flatMap(base => [base + '.tex', base + '.pdf'])];
  for (const path of required) assert(files.includes(path), 'Missing or ignored ' + path);
  console.log(files.length + ' public files including tracked and untracked paths: ASCII PASS');
}

function metadata() {
  const z = JSON.parse(read('.zenodo.json'));
  assert.deepEqual([z.title, z.version, z.publication_date, z.license, z.upload_type, z.publication_type],
    [title, version, iso, 'MIT', 'publication', 'preprint']);
  assert.deepEqual(z.creators, [{ name: author }]);
  assert.deepEqual(z.contributors ?? [], []);
  assert.equal(z.related_identifiers[0].identifier, url);
  assert(!('doi' in z));
  assert.match(z.description, /OpenAI Codex/);
  assert(z.description.includes('without valuation conditions at two or three'));
  const cff = read('CITATION.cff').replaceAll('\r\n', '\n');
  assert.doesNotMatch(cff, /^ *doi:/m);
  assert.deepEqual(cff.match(/^ *title:.*$/gm), ['title: "' + title + '"', '  title: "' + title + '"']);
  assert.deepEqual(cff.match(/^ *(?:version|date-released|license|year|month|notes|url|repository-code):.*$/gm),
    ['version: "' + version + '"', 'date-released: "' + iso + '"', 'repository-code: "' + url + '"',
      'license: MIT', '  year: 2026', '  month: 12', '  notes: "' + release + '"', '  url: "' + url + '"']);
  const byline = '- family-names: "' + author + '"';
  assert.deepEqual(cff.match(/^ *authors:.*(?:\n *-.*)*/gm),
    ['authors:\n  ' + byline, '  authors:\n    ' + byline]);
  assert(z.description.startsWith(JSON.parse(/^abstract: (.+)$/m.exec(cff)[1]) + ' '));
  const md = read('README.md').replaceAll('\r\n', '\n');
  assert.deepEqual(md.match(/^(?:# |Preprint v|\*\*Sole responsible author\*\*).+$/gm),
    ['# ' + title, release, '**Sole responsible author** ' + author]);
  assert(md.includes(url) && md.includes('OpenAI Codex'));
  assert(md.includes('Independent AI review of v' + version + ' is complete. This is not formal peer review.'));
  assert(md.includes('no valuation conditions on j above two or three.'));
  assert.deepEqual(md.match(/^\| .+ \|$/gm), [
    '| Some real conjugate of j | Primes |', '| --- | --- |',
    '| (-16/27,0) or (0,infinity) | 3 mod 4 |', '| (-infinity,-16/27) | 2 mod 3 |'
  ]);
  for (const ref of ['2511.07814v1', '2612.05851v1', '2612.35850v1']) {
    assert(md.includes(ref) && read(editions[0] + '.tex').includes(ref));
  }
  assert(read('LICENSE').includes('Copyright (c) 2026 ' + author));
}

function paper() {
  const src = read(editions[0] + '.tex');
  assert.equal(src, read(editions[1] + '.tex'), 'Different TeX editions');
  ascii(src, 'TeX');
  assert.doesNotMatch(src, /check\s*\.\s*mjs|\.github\b|\.mjs\b|round[\s_-]*1|stage[\s_-]*c\b|[a-z]:[\\/](?!\/)[\w.-]+[\\/]|workshop[\\/]|\/(?:home|mnt|Users|workspace)\//i);
  const tex = src.replaceAll('\r\n', '\n').replace(/(?<!\\)%.*/g, '');
  const matches = pattern => Array.from(tex.matchAll(pattern), m => m[1]);
  assert.deepEqual(matches(/\\title(?:\[[^\]]*\])?\{([^}]*)\}/g), [title]);
  assert.deepEqual(matches(/pdftitle=\{([^}]*)\}/g), [title]);
  assert.deepEqual(matches(/\\author\{([^}]*)\}/g), [author]);
  assert.deepEqual(matches(/pdfauthor=\{([^}]*)\}/g), [author]);
  assert.deepEqual(matches(/\\date\{([^}]*)\}/g), [date + ' (v' + version + ')']);
  assert(tex.includes('hypertexnames=false') && tex.includes('{amsart}'));
  assert.match(tex, /Methodology and AI Assistance Disclosure\}\s+omoriray directed[^]*?OpenAI Codex/);
  const labels = matches(/\\label\{([^}]+)\}/g);
  const refs = matches(/\\(?:ref|eqref|pageref|autoref|nameref)\*?\{([^}]+)\}/g);
  const keys = matches(/\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}/g);
  const cites = matches(/\\cite(?:\[[^\]]*\])?\{([^}]+)\}/g)
    .flatMap(group => group.split(',').map(k => k.trim()));
  assert(labels.length && keys.length);
  assert.equal(new Set(labels).size, labels.length, 'Duplicate label');
  assert.equal(new Set(keys).size, keys.length, 'Duplicate bibliography key');
  assert.deepEqual(refs.filter(k => !labels.includes(k)), [], 'Unresolved references');
  assert.deepEqual(new Set(cites), new Set(keys), 'Citation mismatch');
  assert.deepEqual(matches(/\\begin\{theorem\}\\label\{([^}]+)\}/g), ['main', 'single', 'common']);
  assert(tex.includes(String.raw`\begin{corollary}[Conditional on Dirichlet GRH]\label{grh}`));
  const main = tex.split(String.raw`\begin{theorem}\label{main}`)[1].split(String.raw`\begin{theorem}\label{single}`)[0];
  assert.doesNotMatch(main, /v_\{?[23]|finite-place hypotheses/);
  assert(main.includes('valuations of $j_0$ above two or three.'));
  console.log('Metadata and TeX sync PASS, ' + labels.length + ' labels, ' + keys.length + ' references');
}

function pages(pdf, path) {
  ascii(pdf, path);
  assert(pdf.startsWith('%PDF-1.5\n%ASCII\n') && pdf.endsWith('%%EOF\n'), path);
  const streams = [...pdf.matchAll(/\nstream\n([\da-f\n]+)>\nendstream/g)]
    .map(m => inflateSync(Buffer.from(m[1].replaceAll('\n', ''), 'hex')).toString('latin1'));
  const hex = value => Buffer.from('\ufeff' + value, 'utf16le').swap16().toString('hex');
  assert(streams.some(s => s.includes('/Title<' + hex(title) + '>/Author<' + hex(author) + '>')),
    'PDF title or author mismatch');
  const content = streams.filter(s => s.includes(' BT '));
  assert(content.length, 'Missing PDF page streams');
  return content;
}

const env = { ...process.env, SOURCE_DATE_EPOCH: String(Date.parse(iso) / 1000) };
if (process.platform === 'win32') env.FONTCONFIG_FILE = join(process.cwd(), '.github/fonts.conf');
const offline = existsSync('.tectonic-cache');
if (offline) env.TECTONIC_CACHE_DIR = join(process.cwd(), '.tectonic-cache');

function compile(base) {
  const build = base + '.build.log';
  const fd = openSync(build, 'w');
  try {
    const options = { env, stdio: ['ignore', fd, fd] };
    execFileSync('tectonic', ['--version'], options);
    execFileSync('tectonic', ['-X', 'compile', ...(offline ? ['--only-cached'] : []),
      '--keep-logs', base + '.tex'], options);
  } finally {
    closeSync(fd);
  }
  const output = read(build);
  assert.match(output, /^Tectonic 0\.17\.0\r?\n/);
  const log = read(base + '.log');
  const issues = (output + '\n' + log).split(/\r?\n/).filter(line =>
    /warning:|error:|^!|overfull|underfull|undefined (references|citations)|missing character|fontconfig error|(?:LaTeX|Font|Package \S+) Warning/i.test(line));
  assert.equal(issues.length, 0, issues.join('\n'));
  return Number(/Output written on .+?\((\d+) pages?[,)]/.exec(log)[1]);
}

metadata();
paper();
const counts = editions.map(compile);
execFileSync(process.execPath, ['scripts/ascii-pdf.mjs'], { stdio: 'inherit' });
publicFiles();
const content = editions.map((base, i) => {
  const path = base + '.pdf';
  const rebuilt = pages(read(path), path);
  assert.equal(rebuilt.length, counts[i]);
  if (process.argv.includes('--compare-head')) {
    assert.deepEqual(rebuilt, pages(git('cat-file', 'blob', 'HEAD:' + path), path), 'Stale PDF ' + path);
  }
  console.log(path + ': ' + counts[i] + ' pages, errors=0 warnings=0 overfull=0 underfull=0 undefined=0');
  return rebuilt;
});
assert.deepEqual(content[0], content[1], 'PDF pages differ');
assert(read(editions[0] + '.pdf') === read(editions[1] + '.pdf'), 'PDF bytes differ');
const certificates = capture(process.platform === 'win32' ? 'python' : 'python3',
  ['-E', '-B', 'scripts/verify_certificates.py']);
process.stdout.write(certificates);
const buckets = /^(?:independent_recomputations|algebraic_identities|input_mutations|source_bindings)=\d+$/gm;
const countsInReadme = read('README.md').match(buckets);
assert.equal(countsInReadme?.length, 4);
assert.deepEqual(certificates.match(buckets), countsInReadme, 'Stale README certificate counts');
console.log('All checks PASS');
