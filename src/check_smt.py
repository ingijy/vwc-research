"""Optional extra check with the system Z3 shared library."""
import ctypes as C
from ctypes.util import find_library
from pathlib import Path
lib=C.CDLL(find_library('z3') or 'libz3.so')
def fn(name,ret,*args):
    f=getattr(lib,name);f.argtypes=args;f.restype=ret;return f
void=C.c_void_p;cs=C.c_char_p
cfg=fn('Z3_mk_config',void)()
ctx=fn('Z3_mk_context_rc',void,void)(cfg)
fn('Z3_del_config',None,void)(cfg)
print('Z3',fn('Z3_get_full_version',cs)().decode())
src=Path(__file__).with_name('bound_arithmetic.smt2').read_bytes()
result=fn('Z3_eval_smtlib2_string',cs,void,cs)(ctx,src).decode()
print(result,end='')
if result.split()!=['unsat']*4:
    raise ValueError('Expected four unsatisfiable arithmetic negations')
fn('Z3_del_context',None,void)(ctx)
print('four arithmetic negations are unsatisfiable; scope excludes graph arguments')
