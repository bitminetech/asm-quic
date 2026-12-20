import Proofs.QuicOnClientHelloARM64MatchTestSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def signatureTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1744,4,[(.read,slot p b 8,8)]⟩,
   ⟨b.entry+1748,4,[]⟩]

theorem signatureTestScope (e : Loaded l a) : Scoped os.profile a.b (signatureTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1744)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 8,8))
      (show reads os.profile a.b (slot os.profile a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1748)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem signatureTest (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1744 cur xs q mark)
    (value : wordAt (bytes s.mem) (slot os.profile a.b 8) = (SigalgsOk.reference payload).2) :
    ∃ t, Route engine os.profile a.b c ((signatureTestLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if SigalgsOk.offersP256 payload then 1752 else 660) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have addr : s.sp+8 = slot os.profile a.b 8 := by rw [f.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+8) = (SigalgsOk.reference payload).2 := by
    rw [addr,read_word _ _ fit];exact value
  have p0 : s.pc = a.b.entry + 1744 := f.pc
  let u := inst1744 s
  have r0 := at_inst1744 e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (Framed.read e f.frame _ _ (by rw [addr];exact .inr (.inr (.inl
      (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
        (e.geometry.slotInside (i := 8) (by omega) (by decide)))))))
  have p1 : u.pc = a.b.entry + 1748 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1748 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (signatureTestLog os.profile a.b) s (inst1748 u) := by
    unfold signatureTestLog
    rw [← addr]
    exact r0.append r1
  have flag : (reg u 0 = 0) ↔ SigalgsOk.offersP256 payload = false := by
    change s.mem.read64 (s.sp+8) = 0 ↔ _
    rw [data,SigalgsOk.reference]
    cases SigalgsOk.offersP256 payload <;> decide
  have run := Route.block (c := c) path (signatureTestScope e)
  simp only [inst1748,flag] at run
  cases eq : SigalgsOk.offersP256 payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + (-1088) = a.b.entry + 660 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1752 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.cursor⟩⟩

def alpnTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1836,4,[(.read,slot p b 8,8)]⟩,
   ⟨b.entry+1840,4,[]⟩]

theorem alpnTestScope (e : Loaded l a) : Scoped os.profile a.b (alpnTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1836)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 8,8))
      (show reads os.profile a.b (slot os.profile a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1840)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnTest (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1836 cur xs q mark)
    (value : wordAt (bytes s.mem) (slot os.profile a.b 8) = (AlpnLibp2p.reference payload).2) :
    ∃ t, Route engine os.profile a.b c ((alpnTestLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if AlpnLibp2p.offersLibp2p payload then 1844 else 660) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have addr : s.sp+8 = slot os.profile a.b 8 := by rw [f.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+8) = (AlpnLibp2p.reference payload).2 := by
    rw [addr,read_word _ _ fit];exact value
  have p0 : s.pc = a.b.entry + 1836 := f.pc
  let u := inst1836 s
  have r0 := at_inst1836 e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (Framed.read e f.frame _ _ (by rw [addr];exact .inr (.inr (.inl
      (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
        (e.geometry.slotInside (i := 8) (by omega) (by decide)))))))
  have p1 : u.pc = a.b.entry + 1840 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1840 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (alpnTestLog os.profile a.b) s (inst1840 u) := by
    unfold alpnTestLog
    rw [← addr]
    exact r0.append r1
  have flag : (reg u 0 = 0) ↔ AlpnLibp2p.offersLibp2p payload = false := by
    change s.mem.read64 (s.sp+8) = 0 ↔ _
    rw [data,AlpnLibp2p.reference]
    cases AlpnLibp2p.offersLibp2p payload <;> decide
  have run := Route.block (c := c) path (alpnTestScope e)
  simp only [inst1840,flag] at run
  cases eq : AlpnLibp2p.offersLibp2p payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + (-1180) = a.b.entry + 660 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1844 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.cursor⟩⟩

end Quic.OnClientHello.ARM64
