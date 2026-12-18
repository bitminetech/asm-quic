import Proofs.QuicCertExtsX86Relative

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}

def memoLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 741,5,[(.write,b.slot os.profile 48,8)]⟩,
   ⟨b.entry + 746,5,[(.write,b.slot os.profile 56,8)]⟩,
   ⟨b.entry + 751,2,[]⟩]

theorem memoScope (e : Loaded load a) :
    Scoped os.profile a.b (memoLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 741) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 48,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 746) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 56,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 751) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem memo (e : Loaded load a) {r : Result} (c : Relative a s d i r) :
    ∃ t, Runs a (memoLog a.b os) s t ∧ bytes t.mem = putResult os.profile a.b (bytes s.mem) r ∧
      Rejoin a t d i := by
  have b := c.ready
  have h := b.active
  have g := e.geometry
  have cell0 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).1
  have cell1 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).1
  have change : LocalChange os.profile a.b (bytes s.mem) (putResult os.profile a.b (bytes s.mem) r) :=
    ChangedWithin.chain (localStore g _ (k := 48) (by decide) _)
      (localStore g _ (k := 56) (by decide) _)
  have p := h.atPC
  have p0 : s.regs.rsp+80 = a.b.slot os.profile 48 := by rw [h.stack];exact slotAt a.b os 48
  let v := op4c89442450 s
  obtain ⟨f0,m0⟩ := store_at e p.frame (t := v) (w := lo r) (.inr cell0)
    (by unfold v op4c89442450;rw [p0,c.first])
  have pv : At a v 746 := by
    refine ⟨?_,p.live,f0⟩
    change s.rip+5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have p1 : v.regs.rsp+88 = a.b.slot os.profile 56 := by
    change s.regs.rsp+88 = _
    rw [h.stack];exact slotAt a.b os 56
  have last : v.regs.r9 = hi r := c.last
  let u := op4c894c2458 v
  obtain ⟨f1,m1⟩ := store_at e pv.frame (t := u) (w := hi r) (.inr cell1)
    (by unfold u op4c894c2458;rw [p1,last])
  have pu : At a u 751 := by
    refine ⟨?_,p.live,f1⟩
    change v.rip+5 = _
    rw [pv.pc,BitVec.add_assoc];rfl
  have dest : u.rip+2+81 = a.b.entry+834 := by rw [pu.pc];unfold buffers;bv_omega
  have jmp := site178 e pu (by rw [dest];exact canonicalSite e _ (by decide))
  have path := (site176 e p).append ((site177 e pv).append jmp)
  simp only [observe,p.pc,pv.pc,pu.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,p0,p1,List.cons_append,List.nil_append] at path
  let t := opeb51 u
  have pc : At a t 834 := ⟨dest,p.live,f1⟩
  have eq : bytes t.mem = putResult os.profile a.b (bytes s.mem) r := by
    change bytes u.mem = _
    rw [m1,m0];rfl
  rw [←eq] at change
  have bank := bank_update e h.bank change
  have live : Live a t 834 := ⟨pc,h.stack,bank,h.ambient,h.out⟩
  exact ⟨t,path,eq,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit⟩

end Quic.CertExts.X86_64
