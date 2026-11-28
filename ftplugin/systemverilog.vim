" Vim filetype plugin file
" Language:	systemverilog
" Maintainer:	sqlmap3 < https://github.com/sqlmap3 >
" Version:	0.1
" First Change:	Sat Dec 06 11:15:30 CST 2025
" Last Change:	Sat Dec 08 19:23:33 CST 2025

" Only do this when not done yet for this buffer
if exists("b:did_ftplugin")
  finish
endif

" Don't load another plugin for this buffer
let b:did_ftplugin = 1
let s:keepcpo = &cpo
set cpo&vim

" Undo the plugin effect
let b:undo_ftplugin = "setlocal fo< com< commentstring< suffixesadd< include< define<"
    \ . "| unlet! b:browsefilter b:match_ignorecase b:match_words"

" Set 'formatoptions' to break comment lines but not other lines,
" and insert the comment leader when hitting <CR> or using "o".
setlocal fo-=t fo+=croqlm1

" Set 'comments' to format dashed lists in comments.
setlocal comments=sO:*\ -,mO:*\ \ ,exO:*/,s1:/*,mb:*,ex:*/,://

" Line-comment string for gc (Neovim) / vim-commentary.
setlocal commentstring=//\ %s
" gf on `include "...", [i / [d for `define'd macros.
setlocal suffixesadd=.sv,.svh,.v,.vh
setlocal include=^\\s*`include\\>
setlocal define=^\\s*`define\\>

" Format comments to be up to 78 characters long
"if &textwidth == 0 
"  setlocal tw=78
"endif

" Win32 can filter files in the browse dialog
"if has("gui_win32") && !exists("b:browsefilter")
"  let b:browsefilter = "Verilog Source Files (*.v)\t*.v\n" .
"	\ "All Files (*.*)\t*.*\n"
"endif

" Let the matchit plugin know what items can be matched.
if exists("loaded_matchit")
  let b:match_ignorecase=0
  let b:match_words=
    \ '\<begin\>:\<end\>,' .
    \ '\<if\>:\<else\>,' .
    \ '\<else\>:\<if\>,' .
    \ '\<assert\>\%(\s\+property\)\=:\<else\>,' .
    \ '\<else\>:\<assert\>\%(\s\+property\)\=,' .
    \ '\<else\>:\<final\>,' .
    \ '\<final\>:\<else\>,' .
    \ '`if\%[n]def\>:`els\%(if\|e\)\>:`endif\>,' .
    \ '\<case\%[xz]\>\|\<randcase\>:\<endcase\>,' .
    \ '\%(disable\s\+\)\@<!\<fork\>:\<\%(join_none\|join_any\|join\)\>,' .
    \ '\<module\>:\<endmodule\>,' .
    \ '\<function\>:\<return\>:\<endfunction\>,' .
    \ '\<task\>:\<endtask\>,' .
    \ '\<program\>:\<endprogram\>,' .
    \ '\<package\>:\<endpackage\>,' .
    \ '\<config\>:\<endconfig\>,' .
    \ '\<class\>:\<endclass\>,' .
    \ '\<covergroup\>:\<endgroup\>,' .
    \ '\<packet\>:\<endpacket\>,' .
    \ '\<interface\>:\<endinterface\>,' .
    \ '\<clocking\>:\<endclocking\>,' .
    \ '\<property\>:\<endproperty\>,' .
    \ '\<sequence\>:\<endsequence\>,' .
    \ '\<checker\>:\<endchecker\>,' .
    \ '\<primitive\>:\<endprimitive\>,' .
    \ '\<table\>:\<endtable\>,' .
    \ '\<randsequence\>:\<endsequence\>,' .
    \ '\<generate\>:\<endgenerate\>,' .
    \ '\<specify\>:\<endspecify\>,' .
    \ '`uvm_object\%(_param\)\=_utils_begin\>:`uvm_object_utils_end\>,' .
    \ '`uvm_component\%(_param\)\=_utils_begin\>:`uvm_component_utils_end\>'
endif

" Quickfix integration with sv-lsp: :SVCheck runs `sv-lsp check` on the
" current file (no arguments) or with the given check arguments (e.g.
" :SVCheck -f run.f) and fills the quickfix list, one item per diagnostic.
" Binary: g:sv_lsp_path (default 'sv-lsp'). See autoload/svcheck.vim.
command! -buffer -nargs=* -complete=file SVCheck call svcheck#Run(<q-args>)
let b:undo_ftplugin .= "|delcommand SVCheck"

" Optional code folding (vhda/verilog_systemverilog.vim style).
" Enable in your vimrc BEFORE opening an SV file:
"   let g:systemverilog_syntax_fold = 'default'   " or 'all' / ['block', ...]
" Values: block, begin_blocks, comment, conditional, define, instance, marker
if exists("g:systemverilog_syntax_fold")
  setlocal foldmethod=expr
  setlocal foldexpr=systemverilog#FoldExpr()
  setlocal foldtext=systemverilog#FoldText()
  let b:undo_ftplugin .= "|setlocal foldmethod< foldexpr< foldtext<"
endif

let &cpo = s:keepcpo
unlet s:keepcpo
