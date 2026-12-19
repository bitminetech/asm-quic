import Proofs.QuicTPWriteRISCV64Cursor

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

variable {m₀ : Bytes}

def selectLog0 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 36,fetchWidth (address b.entry 36) 36,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 38,fetchWidth (address b.entry 38) 38,[(.read,b.config+80,8)]⟩]

theorem Cursor.select0 (h : Cursor l a m xs 36 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 1 x.idle).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) ((selectLog0 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 0 1 x.idle xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode 1 x.idle) 86 t := by
  have g := e.geometry
  have w := input.idleWord g (initial.compose h.data.stable)
  have scope : Scoped .linuxRV a.b (selectLog0 a.b) := by
    unfold selectLog0
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 36).2;omega) (fw 36).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 38).2;omega) (fw 38).1 (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u := regStep l.actualEntry 36 s 11 1
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 1 rfl
  change At (a := a) l u 38 at p1
  have first : HasWord u 11 1 := word_set (validReg _ (by decide)) _
  have f1 : Steady s u := (Steady.refl _).move (by simp [xreg,ScratchRegister])
  have cfg : HasWord u 8 a.b.config := h.carry.config.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 8) (dst := 12) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ cfg 80 rfl (a.b.config+80)
    rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read := (mappedWord w.fit (show bytes a u = bytes a s from rfl)).trans w.value
  rw [read] at r1 p2
  let v2 := regStep l.actualEntry 38 u 12 (BitVec.ofNat 64 x.idle.val)
  have addr : reg u .x8 = a.b.config := by
    have q : u.regs.get? .x8 = some a.b.config := cfg
    simp [reg,q]
  change At (a := a) l v2 40 at p2
  have f2 : Steady s v2 := f1.move (by simp [xreg,ScratchRegister])
  have next : Cursor l a m xs (putBegin 0) v2 := by
    refine ⟨p2,h.data,h.carry.next ?_,(h.dst.regKeep (by decide)).regKeep (by decide),f2.sp h.sp⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact f2 _ (by simp [ScratchRegister])
  have steps : Runs a (selectLog0 a.b) s v2 := by
    unfold selectLog0
    rw [e.located.entry,← addr]
    exact r0.append r1
  have key : HasWord v2 11 1 := first.regKeep (by decide)
  have value : HasWord v2 12 (BitVec.ofNat 64 x.idle.val) := word_set (validReg _ (by decide)) _
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 1) (v := x.idle) e z key value fit
  exact ⟨t,es,Route.append (.block steps.path scope) route,trace,c⟩

end Quic.TPWrite.RISCV64
