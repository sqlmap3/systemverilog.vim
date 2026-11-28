" svcheck.vim -- quickfix integration for the sv-lsp checker.
"
" Parses the grouped text output of `sv-lsp check`:
"
"   [!] /path/to/file.sv
"     Line 3:14 [SV1001 error]: Undeclared identifier 'foo'
"
" and turns each diagnostic line into its own quickfix item (plain
" errorformat cannot do this: its multi-line %A/%C form merges all
" diagnostics of one file into a single entry, so :cnext cannot step
" through them).
"
" Entry points:
"   svcheck#Run({args})   run the checker and fill the quickfix list
"   svcheck#Parse({lines})  pure parser, returns a list of qf item dicts
"
" The checker binary is g:sv_lsp_path (default: 'sv-lsp' from $PATH).

let s:keepcpo = &cpo
set cpo&vim

function! svcheck#Parse(lines) abort
  let l:items = []
  let l:file = ''
  for l:line in a:lines
    let l:m = matchlist(l:line, '^\[!\]\s\+\(.*\)$')
    if !empty(l:m)
      let l:file = l:m[1]
      continue
    endif
    let l:d = matchlist(l:line,
          \ '^\s\+Line\s\+\(\d\+\):\(\d\+\)\s\+\[\(SV\d\+\)\s\+\(\w\+\)\]:\s\+\(.*\)$')
    if !empty(l:d) && !empty(l:file)
      let l:type = l:d[4] ==# 'error' ? 'E' : (l:d[4] ==# 'warning' ? 'W' : 'I')
      call add(l:items, {
            \ 'filename': l:file,
            \ 'lnum': str2nr(l:d[1]),
            \ 'col': str2nr(l:d[2]),
            \ 'type': l:type,
            \ 'nr': str2nr(l:d[3][2:]),
            \ 'text': '[' . l:d[3] . '] ' . l:d[5],
            \ })
    endif
  endfor
  return l:items
endfunction

function! svcheck#Run(args) abort
  let l:bin = get(g:, 'sv_lsp_path', 'sv-lsp')
  if !executable(l:bin)
    echohl ErrorMsg
    echom 'SVCheck: sv-lsp executable not found: ' . l:bin
    echohl None
    return
  endif
  if empty(a:args)
    let l:target = expand('%:p')
    if empty(l:target)
      echohl ErrorMsg
      echom 'SVCheck: current buffer has no file; pass check arguments instead'
      echohl None
      return
    endif
    let l:cmd = shellescape(l:bin) . ' check ' . shellescape(l:target)
  else
    let l:cmd = shellescape(l:bin) . ' check ' . a:args
  endif
  let l:items = svcheck#Parse(systemlist(l:cmd))
  call setqflist([], 'r', {'title': 'sv-lsp check', 'items': l:items})
  if empty(l:items)
    echom 'SVCheck: no issues found'
  else
    copen
    echom 'SVCheck: ' . len(l:items) . ' issue(s) in quickfix'
  endif
endfunction

let &cpo = s:keepcpo
unlet s:keepcpo
