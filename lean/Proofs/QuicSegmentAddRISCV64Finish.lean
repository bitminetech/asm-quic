import Proofs.QuicSegmentAddRISCV64Write


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


structure Final (a : Invocation) (t : RAMMachine) : Prop where
  done : Done 0 a (bytes a t) t
  state : Mirror a.b.extent (view (bytes a t) a.b.state) a.x.output.arena
  result : ∀ i < 8, view (bytes a t) a.b.outcome i =
    (EthLib.Base.ByteOrder.toLE 8 a.x.output.error).getD i 0

theorem conclude (e : Loaded load a) {m : Bytes} {err : Nat}
    (h : Live a s 196) (word : HasWord s 5 (BitVec.ofNat 64 err))
    (ok : err < 2^64) (cur : Mirror a.b.extent (view (bytes a s) a.b.state) m)
    (eq : a.x.output = ⟨m,err⟩) :
    ∃ t, Runs a (writeLog a.b ++ exitLog a.b) s t ∧ Final a t := by
  obtain ⟨t,path,done,same⟩ := writeResult e h word
  refine ⟨t,path,?_,?_,?_⟩
  · rw [same];exact done
  · rw [same,eq];exact resultState e.geometry cur _
  · rw [same,eq];exact resultBytes _ _ ok

def successLog (b : Buffers) : List Event :=
  [⟨b.entry + 194,2,[]⟩]

theorem successScope (e : Loaded load a) :
    Scoped .linuxRV a.b (successLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 194) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem success (e : Loaded load a) {m : Bytes} (h : Live a s 194)
    (cur : Mirror a.b.extent (view (bytes a s) a.b.state) m)
    (eq : a.x.output = ⟨m,0⟩) :
    ∃ t, Runs a (successLog a.b ++ (writeLog a.b ++ exitLog a.b)) s t ∧ Final a t := by
  have p68 : At (a := a) load s 194 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r68,p69⟩ := one_addi e p68 (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u69 := regStep load.actualEntry 194 s 5 0
  change At (a := a) load u69 196 at p69
  let v := u69
  have run := r68
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  have path : Runs a (successLog a.b) s v := by unfold successLog;rw [e.entry];exact run
  have live : Live a v 196 := by
    refine ⟨?_,h.frame.mem p69.frame rfl,?_,h.bank,?_⟩
    · rw [e.entry];exact p69.pc
    · exact (h.stack).regKeep (by decide)
    · exact (h.out).regKeep (by decide)
  have val : HasWord v 5 (BitVec.ofNat 64 0) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨t,exit,done⟩ := conclude e live val (by decide) cur eq
  exact ⟨t,path.append exit,done⟩

def failureLog (b : Buffers) : List Event :=
  [⟨b.entry + 190,2,[]⟩,
   ⟨b.entry + 192,4,[]⟩]

theorem failureScope (e : Loaded load a) :
    Scoped .linuxRV a.b (failureLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 190) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem failure (e : Loaded load a) {m : Bytes} (h : Live a s 190)
    (cur : Mirror a.b.extent (view (bytes a s) a.b.state) m)
    (eq : a.x.output = ⟨m,1⟩) :
    ∃ t, Runs a (failureLog a.b ++ (writeLog a.b ++ exitLog a.b)) s t ∧ Final a t := by
  have p66 : At (a := a) load s 190 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r66,p67⟩ := one_addi e p66 (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u67 := regStep load.actualEntry 190 s 5 1
  change At (a := a) load u67 192 at p67
  obtain ⟨r67,next⟩ := one_jal e p67 (by decide) (dest := 196)
    (4) rfl (pc_relative _ _ rfl) (by decide)
  let v := jumpStep load.actualEntry 192 u67 (address load.actualEntry 196)
  have run := r66.append (r67)
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  have path : Runs a (failureLog a.b) s v := by unfold failureLog;rw [e.entry];exact run
  have live : Live a v 196 := by
    refine ⟨?_,h.frame.mem next.frame rfl,?_,h.bank,?_⟩
    · rw [e.entry];exact next.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
  have val : HasWord v 5 (BitVec.ofNat 64 1) := jump_keeps (word_set (n := 5) (validReg _ (by decide)) _) (by decide) (by decide)
  obtain ⟨t,exit,done⟩ := conclude e live val (by decide) cur eq
  exact ⟨t,path.append exit,done⟩


end Quic.SegmentAdd.RISCV64
