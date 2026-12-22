import Proofs.QuicOnFinX86Compare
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

def equalLog (base sp : Val) : List Quic.Equal.Registered.Event :=
  let pc := equalPC base
  [Quic.Equal.X86_64.atOffset pc 0 (some (sp-72,8)),Quic.Equal.X86_64.atOffset pc 3] ++
    Quic.Equal.X86_64.loopTrace pc (sp-104) (sp-136) (sp-64) (sp-176) 32

structure Compared (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+163
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-168
  clean : Clean s t.mem
  bit : let x := t.mem.readSize .q (s.regs.rsp-64); x = 0 ∨ x = 1
  result : mask (t.mem.readSize .q (s.regs.rsp-64)) = status (pointers base s) (count s) s.mem.read

theorem compareRun (e : Entry os base s) (r : Supply os link base s) (h : Compare base s t) :
    ∃ u, Quic.Equal.X86_64.Executes (equalPC base) (equalLog base s.regs.rsp) t u ∧
      (equalLog base s.regs.rsp).length = 332 ∧ Compared base s u := by
  obtain ⟨u,path,n,pc,live,_,_,_,_,_,_,sp,_,flags,_,_,_,mem⟩ :=
    Quic.Equal.X86_64.fetchedCall _ _ (h.entry e r)
  have trace : Quic.Equal.X86_64.traceAt (equalPC base) t = equalLog base s.regs.rsp := by
    rw [Quic.Equal.X86_64.traceAt,h.count32,Quic.Equal.X86_64.entryTrace,
      h.sp,h.wire,h.mac,h.size,h.dst]
    rfl
  rw [trace] at path n
  rw [h.count32] at n mem
  rw [h.dst] at mem
  refine ⟨u,path,n,pc.trans h.link,live,?_,?_,?_,?_,?_⟩
  · rw [flags];exact h.forward
  · rw [sp,h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · rw [mem];exact h.clean.write e (i:=8) (by decide) (by decide) _
  · rw [mem,read_write_word]
    simp only [Quic.Equal.reference]
    split <;> simp
  · rw [mem,read_write_word]
    exact h.result

def masked (x : Val) : Val := Value.trunc .d (Value.trunc .d x &&& 307#64)

theorem mask_eq (x : Val) (bit : x = 0 ∨ x = 1) :
    masked (Value.trunc .d (Value.trunc .d x - 1)) = mask x := by
  rcases bit with rfl | rfl <;> rfl

structure Clearing (base : Val) (s t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base+(if i = 0 then 190 else 176)
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-168
  clean : Clean s t.mem
  index : t.regs.rcx = BitVec.ofNat 64 i
  answer : masked t.regs.rax = status (pointers base s) (count s) s.mem.read

def resultLog (base sp : Val) : List Event :=
  [⟨base+163,5,[(.read,sp-64,8)]⟩,⟨base+168,3,[]⟩,⟨base+171,5,[]⟩]

theorem resultPath (e : Entry os base s) (h : Compared base s t) :
    ∃ u, Path base t (resultLog base s.regs.rsp) u ∧ Clearing base s u 8 := by
  have code := h.clean.stable.code e
  have p := single163 code h.pc h.live
  have addr : t.regs.rsp+104 = s.regs.rsp-64 := by
    rw [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  rw [addr] at p
  let a := op163 t
  have pa : a.rip = base+168 := by change t.rip+5 = _;rw [h.pc,BitVec.add_assoc];rfl
  have q := single168 (s:=a) code pa h.live
  let b := op168 a
  have pb : b.rip = base+171 := by change a.rip+3 = _;rw [pa,BitVec.add_assoc];rfl
  have j := single171 (s:=b) code pb h.live
  refine ⟨_,p.trans (q.trans j),?_,h.live,h.forward,h.sp,h.clean,rfl,?_⟩
  · change b.rip+5 = base+176
    rw [pb,BitVec.add_assoc];rfl
  · change masked (Value.trunc .d (Value.trunc .d (t.mem.readSize .q (t.regs.rsp+104)) - 1)) = _
    rw [addr,mask_eq _ h.bit]
    exact h.result

end Quic.OnFin.X86_64
