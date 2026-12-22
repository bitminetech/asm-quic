import Proofs.QuicOnFinX86Clean
import Proofs.QuicEqualX86_64
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {link : LinkProfile}

structure Compare (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = equalPC base
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-176
  wire : t.regs.rdi = s.regs.rsp-104
  mac : t.regs.rsi = s.regs.rsp-136
  size : t.regs.rdx = s.regs.rsp-72
  dst : t.regs.rcx = s.regs.rsp-64
  link : t.mem.readSize .q t.regs.rsp = base+163
  count32 : t.mem.readSize .q t.regs.rdx = 32
  clean : Clean s t.mem
  result : mask (Quic.Equal.reference t.mem.read t.regs.rdi t.regs.rsi 32).2 =
    status (pointers base s) (count s) s.mem.read

def prepareLog (base sp : Val) : List Event :=
  [⟨base+131,3,[]⟩,⟨base+134,5,[]⟩,⟨base+139,9,[(.write,sp-72,8)]⟩,
    ⟨base+148,5,[]⟩,⟨base+153,5,[]⟩,⟨base+158,5,[(.write,sp-168-8,8)]⟩]

theorem prepare (e : Entry os base s) (r : Ready base s t 32)
    (ok : length (pointers base s) = 32) :
    ∃ u, Path base t (prepareLog base s.regs.rsp) u ∧ Compare base s u := by
  have c : Clean s t.mem := ⟨r.stable,r.frame⟩
  have pc : t.rip = base+131 := r.pc
  have p := single131 (s:=t) (r.stable.code e) pc r.live
  let a := op131 t
  have pa : a.rip = base+134 := by change t.rip+3 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single134 (s:=a) (r.stable.code e) pa r.live
  let b := op134 a
  have pb : b.rip = base+139 := by change a.rip+5 = _;rw [pa,BitVec.add_assoc];rfl
  have j := single139 (s:=b) (r.stable.code e) pb r.live
  have addr : b.regs.rsp+96 = s.regs.rsp-72 := by
    change t.regs.rsp+96 = _
    rw [r.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  rw [addr] at j
  let d := op139 b
  have dm : d.mem = countMem s t.mem := by
    change t.mem.writeSize .q (b.regs.rsp+96) 32 = _
    rw [addr];rfl
  have st : Stable s d.mem := by rw [dm];exact (c.count e).stable
  have pd : d.rip = base+148 := by change b.rip+9 = _;rw [pb,BitVec.add_assoc];rfl
  have k := single148 (s:=d) (st.code e) pd r.live
  let f := op148 d
  have pf : f.rip = base+153 := by change d.rip+5 = _;rw [pd,BitVec.add_assoc];rfl
  have l := single153 (s:=f) (st.code e) pf r.live
  let g := op153 f
  have pg : g.rip = base+158 := by change f.rip+5 = _;rw [pf,BitVec.add_assoc];rfl
  have call := call158 (s:=s) (t:=g) (st.code e) pg r.live r.sp e.eqTarget
  let u := invoke s g (equalPC base) (base+163)
  have mem : u.mem = compareMem base s t.mem := by
    change d.mem.writeSize .q (s.regs.rsp-176) (base+163) = _
    rw [dm];rfl
  have wire : u.regs.rdi = s.regs.rsp-104 := by
    change t.regs.rsp+64 = _
    rw [r.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have mac : u.regs.rsi = s.regs.rsp-136 := r.output
  have size : u.regs.rdx = s.regs.rsp-72 := addr
  refine ⟨u,p.trans (q.trans (j.trans (k.trans (l.trans call)))),
    rfl,r.live,r.forward,rfl,wire,mac,size,?_,?_,?_,?_,?_⟩
  · change t.regs.rsp+104 = _
    rw [r.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · exact read_write_word g.mem (s.regs.rsp-176) (base+163)
  · rw [mem,size];exact compareCount e
  · rw [mem];exact c.compare e base
  · rw [mem,wire,mac];exact compareValue e r ok

theorem Compare.entry (h : Compare base s t) (e : Entry os base s) (r : Supply os link base s) :
    Quic.Equal.X86_64.Entry (equalPC base) t := by
  refine ⟨h.pc,h.live,?_,r.eqValid 9 (by decide),r.eqValid 38 (by decide),?_,?_,?_⟩
  · intro i hi
    have hi' : i < 68 := hi
    exact (h.clean.frame _ (e.off.mp (r.eqSeparate i hi'))).trans (r.eqCode _ hi)
  · rw [h.link];exact e.codeValid 163 (by decide)
  · intro i hi j hj eq
    rw [h.dst] at eq
    have w : within (bottom s) 2000 (Quic.Equal.address (s.regs.rsp-64) i) := by
      have k : (Quic.Equal.address (s.regs.rsp-64) i).toNat = s.regs.rsp.toNat-64+i :=
        slotByte e (n:=8) (by decide) hi
      rw [within,e.low,k];have := e.stackLower;omega
    rw [eq] at w
    exact e.off.mp (r.eqSeparate j hj) w
  · intro i hi j hj eq
    rw [h.dst,h.sp] at eq
    change spillAddress s 8 + BitVec.ofNat 64 i = spillAddress s 22 + BitVec.ofNat 64 j at eq
    have w := congrArg BitVec.toNat eq
    rw [slotByte e (by decide) hi,slotByte e (by decide) hj] at w
    have := e.stackLower
    omega

end Quic.OnFin.X86_64
