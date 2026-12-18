import Proofs.QuicCertExtsARM64Relative

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}

def memoLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 624,4,[(.write,b.slot os.profile 48,16)]⟩,
   ⟨b.entry + 628,4,[]⟩]

theorem memoScope (e : Loaded load a) :
    Scoped os.profile a.b (memoLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 624) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 48,16) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 628) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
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
  have p0 : s.sp+48 = a.b.slot os.profile 48 := by rw [h.stack];exact slotAt a.b os 48
  have p1 : s.sp+48+8 = a.b.slot os.profile 56 := by
    rw [h.stack,BitVec.add_assoc];exact slotAt a.b os 56
  have r0 := site156 e p (aligned_sp e h.stack)
    (by rw [p0];exact Framed.write e p.frame _ _ (.inr cell0))
    (by rw [p1];exact Framed.write e p.frame _ _ (.inr cell1))
  let mid := {s with mem := s.mem.write64 (a.b.slot os.profile 48) (lo r)}
  let u := opa90317e4 s
  obtain ⟨f0,m0⟩ := store_at e p.frame (t := mid) (w := lo r) (.inr cell0) rfl
  obtain ⟨f1,m1⟩ := store_at e f0 (t := u) (w := hi r) (.inr cell1)
    (by unfold u opa90317e4 mid;rw [p1,p0,c.first,c.last])
  have pu : At a u 628 := by
    refine ⟨?_,p.live,f1⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have path := r0.append (site157 e pu)
  simp only [observe,p0,List.cons_append,List.nil_append] at path
  let t := op14000013 u
  have pc : At a t 704 := by
    refine ⟨?_,p.live,f1⟩
    change u.pc + 76 = _
    rw [pu.pc,BitVec.add_assoc];rfl
  have eq : bytes t.mem = putResult os.profile a.b (bytes s.mem) r := by
    change bytes u.mem = _
    rw [m1,m0];rfl
  rw [←eq] at change
  have bank := bank_update e h.bank change
  have live : Live a t 704 := ⟨pc,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨t,path,eq,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit⟩

end Quic.CertExts.ARM64
