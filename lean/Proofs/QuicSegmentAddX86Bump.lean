import Proofs.QuicSegmentAddX86TransferByte


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def bumpLog (b : Buffers) : List Event :=
  [⟨b.entry + 223,4,[]⟩,
   ⟨b.entry + 227,4,[]⟩,
   ⟨b.entry + 231,4,[]⟩,
   ⟨b.entry + 235,2,[]⟩]

theorem bumpScope (e : Loaded load a) :
    Scoped os.profile a.b (bumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 223) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 227) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 231) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 235) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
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
    (c : CopyAt a s 223 m g node i (i+1)) :
    ∃ t, Runs a (bumpLog a.b) s t ∧
      CopyAt a t (if i+1 < g.length then 216 else 237) m g node (i+1) (i+1) := by
  have h := c.active
  have src : readPtr a.b a.x.request g i + 1 = readPtr a.b a.x.request g (i+1) := by
    rw [readPtr,readPtr,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have dst : writePtr a.b node i + 1 = writePtr a.b node (i+1) := by
    rw [writePtr,writePtr,BitVec.ofNat_add,BitVec.add_assoc (recordPtr a.b node + 24)];rfl
  have p := h.atPC
  let u65 := op4983c501 s
  have r64 := site64 e p
  have p65 : At a u65 227 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u66 := op4883c101 u65
  have r65 := site65 e p65
  have p66 : At a u66 231 := by
    refine ⟨?_,p65.live,p65.frame⟩
    change u65.rip + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  let u67 := op4883ea01 u66
  have r66 := site66 e p66
  have p67 : At a u67 235 := by
    refine ⟨?_,p66.live,p66.frame⟩
    change u66.rip + 4 = _
    rw [p66.pc,BitVec.add_assoc]
    rfl
  have r67 := site67 e p67
  have cond : Cc.ne.eval u67.flags = decide (i+1 < g.length) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 1 u66.flags) = _
    rw [different,c.count]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←countTest room (i := i),←countStep lt]
    bv_omega
  let dest := a.b.entry + BitVec.ofNat 64 (if i+1 < g.length then 216 else 237)
  let t := {u67 with rip := dest}
  have jump : op75eb u67 = t := by
    unfold op75eb t dest
    rw [cond,p67.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 235#64 + 2 + (-21) = a.b.entry + 216#64 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 216 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r67
  have run := r64.append (r65.append (r66.append (r67)))
  simp only [observe,p.pc,p65.pc,p66.pc,p67.pc,List.cons_append,List.nil_append] at run
  have pc : At a t (if i+1 < g.length then 216 else 237) := ⟨rfl,p.live,p.frame⟩
  refine ⟨t,run,⟨pc,h.stack,h.bank,h.ambient,h.out⟩,c.state,c.limit,c.link,⟨c.locals.successor,c.locals.stop⟩,?_,?_,?_,c.arena⟩
  · change s.regs.r13 + 1 = _
    rw [c.source,src]
  · change s.regs.rcx + 1 = _
    rw [c.dest,dst]
  · change s.regs.rdx - 1 = _
    rw [c.count,countStep lt]

end Quic.SegmentAdd.X86_64
