import Proofs.QuicCertExtsRISCV64ReadRow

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def pointLog (b : Buffers) : List Event :=
  [⟨b.entry + 266,2,[]⟩,
   ⟨b.entry + 268,4,[]⟩,
   ⟨b.entry + 272,4,[]⟩]

theorem pointScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pointLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 266) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 268) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem point (e : Loaded load a) (c : Selected a s 266 d j old len) :
    ∃ t, Runs a (pointLog a.b) s t ∧ bytes a t = bytes a s ∧
      Comparing a t 274 d j old 0 := by
  have look := c.search.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have p97 : At (a := a) load s 266 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs97 : HasWord s 6 (BitVec.ofNat 64 old) := c.offset
  have rhs97 : HasWord s 9 (a.b.base) := b0.base
  obtain ⟨r97,p98⟩ := one_add e p97 (by decide) (lhs := 6) (rhs := 9) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs97 rhs97 rfl
  rw [BitVec.add_comm (BitVec.ofNat 64 old) a.b.base] at r97 p98
  let u98 := regStep load.actualEntry 266 s 6 (inputAt a.b old)
  change At (a := a) load u98 268 at p98
  have lhs98 : HasWord u98 9 (a.b.base) := (b0.base).regKeep (by decide)
  have rhs98 : HasWord u98 23 (BitVec.ofNat 64 d.pos) := (key.measured.first).regKeep (by decide)
  obtain ⟨r98,p99⟩ := one_add e p98 (by decide) (lhs := 9) (rhs := 23) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs98 rhs98 rfl
  let u99 := regStep load.actualEntry 268 u98 7 (inputAt a.b d.pos)
  change At (a := a) load u99 272 at p99
  obtain ⟨r99,p100⟩ := one_addi e p99 (by decide) (src := 0) (dst := 28)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (0) rfl
  let u100 := regStep load.actualEntry 272 u99 28 (0#64)
  change At (a := a) load u100 274 at p100
  have path := r97.append (r98.append (r99))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have saved : Kept s u100 := by
    constructor <;> intro v hv <;> exact (((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have live := saved.live (pc := 274) h (by rw [e.link.current];exact p100.pc)
    (h.frame.mem p100.frame rfl) h.bank
  have held := look.keep saved live
  refine ⟨u100,?_,rfl,⟨held,?_⟩,?_,?_,?_⟩
  · unfold pointLog;rw [e.link.current];exact path
  · exact (((c.search.index).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 7) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 28) (validReg _ (by decide)) _

def bumpLog (b : Buffers) : List Event :=
  [⟨b.entry + 294,2,[]⟩]

theorem bumpScope (e : Loaded load a) :
    Scoped .linuxRV a.b (bumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 294) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem bump (e : Loaded load a) (c : Comparing a s 294 d j old k) :
    ∃ t, Runs a (bumpLog a.b) s t ∧ bytes a t = bytes a s ∧
      Comparing a t 296 d j old (k+1) := by
  have look := c.search.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have p105 : At (a := a) load s 294 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs105 : HasWord s 28 (BitVec.ofNat 64 k) := c.index
  obtain ⟨r105,p106⟩ := one_addi e p105 (by decide) (src := 28) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs105 (1) rfl
  have idx : BitVec.ofNat 64 k + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (k+1) := by
    rw [BitVec.ofNat_add];rfl
  rw [idx] at r105 p106
  let u106 := regStep load.actualEntry 294 s 28 (BitVec.ofNat 64 (k+1))
  change At (a := a) load u106 296 at p106
  have path := r105
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have saved : Kept s u106 := by
    constructor <;> intro v hv <;> exact (hv).regKeep (by decide)
  have live := saved.live (pc := 296) h (by rw [e.link.current];exact p106.pc)
    (h.frame.mem p106.frame rfl) h.bank
  have held := look.keep saved live
  refine ⟨u106,?_,rfl,⟨held,c.search.index.regKeep (by decide)⟩,c.left.regKeep (by decide),c.right.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  · unfold bumpLog;rw [e.link.current];exact path

def duplicateLog (b : Buffers) : List Event :=
  [⟨b.entry + 300,4,[]⟩]

theorem duplicateScope (e : Loaded load a) :
    Scoped .linuxRV a.b (duplicateLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 300) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem duplicate (e : Loaded load a) (c : Live a s 300) :
    ∃ t, Runs a (duplicateLog a.b) s t ∧ bytes a t = bytes a s ∧
      Live a t 562 := by
  have h := c
  have p107 : At (a := a) load s 300 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_jal e p107 (by decide) (dest := 562) 262 rfl
    (pc_relative _ _ rfl) (by decide)
  simp only [observe,e.width] at r
  have save : Kept s (jumpStep load.actualEntry 300 s (address load.actualEntry 562)) := .jump
  refine ⟨jumpStep load.actualEntry 300 s (address load.actualEntry 562),?_,rfl,save.live h ?_ (h.frame.mem m.frame rfl) h.bank⟩
  · unfold duplicateLog;rw [e.link.current];exact r
  · rw [e.link.current];exact m.pc

end Quic.CertExts.RISCV64
