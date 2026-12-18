import Proofs.QuicSegmentAddARM64TransferByte


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def bumpLog (b : Buffers) : List Event :=
  [⟨b.entry + 224,4,[]⟩,
   ⟨b.entry + 228,4,[]⟩,
   ⟨b.entry + 232,4,[]⟩,
   ⟨b.entry + 236,4,[]⟩]

theorem bumpScope (e : Loaded load a) :
    Scoped os.profile a.b (bumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

variable {m : Bytes} {g : Gap} {node i : Nat}

theorem countStep (lt : i < g.length) :
    BitVec.ofNat 64 (g.length - i) - 1 = BitVec.ofNat 64 (g.length - (i+1)) := by
  have eq : g.length - i = (g.length - (i+1)) + 1 := by omega
  rw [eq,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem countTest (room : Space a.b a.x.request g node) :
    (BitVec.ofNat 64 (g.length - (i+1)) ≠ 0#64) ↔ i+1 < g.length := by
  have fit : g.length - (i+1) < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) room.lengthFits
  simp only [Ne,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  change ¬ g.length - (i+1) = 0 ↔ _
  omega

theorem bump (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length)
    (c : CopyAt a s 224 m g node i (i+1)) :
    ∃ t, Runs a (bumpLog a.b) s t ∧
      CopyAt a t (if i+1 < g.length then 216 else 240) m g node (i+1) (i+1) := by
  have h := c.active
  have src : readPtr a.b a.x.request g i + 1 = readPtr a.b a.x.request g (i+1) := by
    rw [readPtr,readPtr,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have dst : writePtr a.b node i + 1 = writePtr a.b node (i+1) := by
    rw [writePtr,writePtr,BitVec.ofNat_add,BitVec.add_assoc (recordPtr a.b node + 24)];rfl
  have p := h.atPC
  let u57 := op910006d6 s
  have r56 := site56 e p
  have p57 : At a u57 228 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u58 := op91000529 u57
  have r57 := site57 e p57
  have p58 : At a u58 232 := by
    refine ⟨?_,p57.live,p57.frame⟩
    change u57.pc + 4 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  let u59 := opd100054a u58
  have r58 := site58 e p58
  have p59 : At a u59 236 := by
    refine ⟨?_,p58.live,p58.frame⟩
    change u58.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have r59 := site59 e p59
  have cond : ((reg u59 10 == 0#64) != true) = decide (i+1 < g.length) := by
    change ((reg s 10 - 1 == 0#64) != true) = _
    rw [c.count,countStep lt]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,ne_eq,beq_iff_eq,decide_eq_true_eq]
    exact countTest room
  let dest := a.b.entry + BitVec.ofNat 64 (if i+1 < g.length then 216 else 240)
  let t := {u59 with pc := dest}
  have jump : opb5ffff6a u59 = t := by
    unfold opb5ffff6a t dest
    rw [cond,p59.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 236#64 + (-20) = a.b.entry + 216#64 := by bv_omega
      rw [eq]
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r59
  have run := r56.append (r57.append (r58.append (r59)))
  have pc : At a t (if i+1 < g.length then 216 else 240) := ⟨rfl,p.live,p.frame⟩
  refine ⟨t,run,⟨pc,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,c.state,c.limit,c.link,⟨c.locals.successor,c.locals.stop⟩,?_,?_,?_,c.arena⟩
  · change reg s 22 + 1 = _
    rw [c.source,src]
  · change reg s 9 + 1 = _
    rw [c.dest,dst]
  · change reg s 10 - 1 = _
    rw [c.count,countStep lt]

end Quic.SegmentAdd.ARM64
