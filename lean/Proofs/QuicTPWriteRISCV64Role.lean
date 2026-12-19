import Proofs.QuicTPWriteRISCV64Source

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

def roleLog (b : Buffers) : List Event :=
  [⟨b.entry+386,fetchWidth (address b.entry 386) 386,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+390,fetchWidth (address b.entry 390) 390,[]⟩]

theorem Cursor.role {m₀ : Bytes} (h : Cursor l a m xs 386 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀) :
    ∃ t, Runs a (roleLog a.b) s t ∧ Scoped .linuxRV a.b (roleLog a.b) ∧
      Cursor l a m xs (if x.server then 394 else 428) t := by
  have g := e.geometry
  have w := input.roleWord g (initial.compose h.data.stable)
  have scope : Scoped .linuxRV a.b (roleLog a.b) := by
    unfold roleLog
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (d := 386) (by rw [span]; have := (fw 386).2;omega) (fw 386).1 (singleAccess w.scope)) ?_
    refine Scoped.cons (g.observed (d := 390) (by rw [span]; have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
    exact Scoped.empty

  obtain ⟨read,p⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.carry.connection 16 rfl (a.b.connection+16)
    rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have value := (mappedWord w.fit (show bytes a s = bytes a s from rfl)).trans w.value
  rw [value] at read p
  let u := regStep l.actualEntry 386 s 5 (BitVec.ofNat 64 x.server.toNat)
  change At (a := a) l u 390 at p
  have val : HasWord u 5 (BitVec.ofNat 64 x.server.toNat) := word_set (validReg _ (by decide)) _
  have f : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have dst : HasWord u 10 (dest a.b xs.length) := h.dst.regKeep (by decide)
  have branch := one_branch e p (target := 428) (lhs := 5) (rhs := 0) (by decide +kernel)
    .eq 38 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have conn : reg s .x9 = a.b.connection := by
    have q : s.regs.get? .x9 = some a.b.connection := h.carry.connection
    simp [reg,q]
  obtain ⟨cut,q⟩ := branch
  have run := read.append cut
  have log : [observe (address l.actualEntry 386) 386 s] ++
      [observe (address l.actualEntry 390) 390 u] = roleLog a.b := by
    rw [roleLog,e.located.entry,← conn]
    rfl
  change Runs a ([observe (address l.actualEntry 386) 386 s] ++
    [observe (address l.actualEntry 390) 390 u]) s _ at run
  rw [log] at run
  refine ⟨_,run,scope,?_⟩
  cases role : x.server <;> rw [role] at q
  · exact ⟨q,h.data,h.carry.steady f.jump,dst.jump,f.jump.sp h.sp⟩
  · exact ⟨q,h.data,h.carry.steady f.skip,dst.skip,f.skip.sp h.sp⟩

end Quic.TPWrite.RISCV64
