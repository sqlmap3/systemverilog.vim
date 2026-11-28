" Parser regression test for svcheck#Parse (autoload/svcheck.vim).
"
" Feeds a fixture in `sv-lsp check` output shape through the parser and
" writes one "file|lnum|col|type|nr|text" line per produced quickfix item
" to $QF_RESULT. test/run_quickfix_test.sh diffs it against
" test/quickfix_check.expected.txt.
set nocompatible

let s:fixture = [
      \ '==> Checking 3 files for syntax and semantic issues...',
      \ '',
      \ '  Line 9:9 [SV1001 error]: orphan diagnostic before any file header',
      \ '[!] /proj/alpha.sv',
      \ '  Line 3:14 [SV1001 error]: Undeclared identifier ''undefined_sig''',
      \ '  Line 5:9 [SV1002 warning]: Something is off here',
      \ '',
      \ '[!] /proj/dir with space/beta.sv',
      \ '  Line 12:1 [SV1013 information]: A note for the reader',
      \ '  a snippet line that must be ignored',
      \ '',
      \ 'Total 3 issue(s) detected.',
      \ ]

let s:items = svcheck#Parse(s:fixture)
let s:got = []
for s:it in s:items
  call add(s:got, printf('%s|%d|%d|%s|%d|%s',
        \ s:it.filename, s:it.lnum, s:it.col, s:it.type, s:it.nr, s:it.text))
endfor
call writefile(s:got, $QF_RESULT)
qa!
