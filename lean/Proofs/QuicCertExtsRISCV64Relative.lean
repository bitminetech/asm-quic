import Proofs.QuicCertExtsRISCV64Again

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}

structure Relative (a : Invocation) (s : RAMMachine) (d : Target) (i : Nat) (r : Result) : Prop where
  ready : Ready a s 484 i (d.count+1)
  limit : HasWord s 20 (BitVec.ofNat 64 d.stop)
  first : HasWord s 14 (lo r)
  last : HasWord s 15 (hi r)

def relativeLog (b : Buffers)  : List Event :=
  [⟨b.entry + 474,2,[(.read,b.slot .linuxRV 40,8)]⟩,
   ⟨b.entry + 476,4,[]⟩,
   ⟨b.entry + 480,4,[]⟩]

theorem relativeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (relativeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 474) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 40,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem relative (e : Loaded load a) (c : Posted a s 474 d i start critical)
    (startLe : a.b.start ≤ start) (stopLe : a.b.start ≤ d.stop)
    (base : wordAt (bytes a s) (a.b.slot .linuxRV 40) = BitVec.ofNat 64 a.b.start) :
    ∃ t, Runs a (relativeLog a.b) s t ∧ bytes a t = bytes a s ∧
      Relative a t d i ⟨true,start-a.b.start,d.stop-a.b.start⟩ := by
  have b := c.ready
  have h := b.active
  have g := e.geometry
  have cell := (g.slotInside (off := 40) (n := 8) (by decide) (by decide)).2
  have p : At (a := a) load s 474 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have ptr : frameBase a.b + 152 = a.b.slot .linuxRV 40 := slotAt a.b 40
  have align : (a.b.slot .linuxRV 40).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have val : mappedBytes (mapping a s) (a.b.slot .linuxRV 40) 8 = BitVec.ofNat 64 a.b.start :=
    (mappedWord (m := bytes a s) (subvalid g.stack cell) rfl).trans base
  obtain ⟨r167,p168⟩ := one_load8 e p (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stack 152 rfl
    _ ptr ⟨.inr (.inr (.inr rfl)),align,.inr (.inr cell)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at r167 p168
  let u168 := regStep load.actualEntry 474 s 5 (BitVec.ofNat 64 a.b.start)
  change At (a := a) load u168 476 at p168
  have lhs168 : HasWord u168 14 (BitVec.ofNat 64 start) := (c.lo).regKeep (by decide)
  have rhs168 : HasWord u168 5 (BitVec.ofNat 64 a.b.start) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r168,p169⟩ := one_sub e p168 (by decide) (lhs := 14) (rhs := 5) (dst := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs168 rhs168 rfl
  rw [subtractStart startLe] at r168 p169
  let u169 := regStep load.actualEntry 476 u168 14 (BitVec.ofNat 64 (start-a.b.start))
  change At (a := a) load u169 480 at p169
  have lhs169 : HasWord u169 15 (BitVec.ofNat 64 d.stop) := ((c.hi).regKeep (by decide)).regKeep (by decide)
  have rhs169 : HasWord u169 5 (BitVec.ofNat 64 a.b.start) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r169,p170⟩ := one_sub e p169 (by decide) (lhs := 15) (rhs := 5) (dst := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs169 rhs169 rfl
  rw [subtractStart stopLe] at r169 p170
  let u170 := regStep load.actualEntry 480 u169 15 (BitVec.ofNat 64 (d.stop-a.b.start))
  change At (a := a) load u170 484 at p170
  have path := r167.append (r168.append (r169))
  simp only [observe,e.width,reg2 h.stack,ptr,List.cons_append,List.nil_append] at path
  have kept : Kept s u170 := by
    constructor <;> intro v hv <;> exact ((hv.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have live := kept.live (pc := 484) h (by rw [e.link.current];exact p170.pc)
    (h.frame.mem p170.frame rfl) h.bank
  refine ⟨u170,?_,rfl,kept.ready b live,kept.limit _ c.limit,?_,?_⟩
  · unfold relativeLog;rw [e.link.current];exact path
  · exact (word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (validReg _ (by decide)) _

end Quic.CertExts.RISCV64
