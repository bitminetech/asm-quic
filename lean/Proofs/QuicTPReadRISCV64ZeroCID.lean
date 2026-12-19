import Proofs.QuicTPReadRISCV64ClearStart
import Proofs.QuicTPReadEraseCID

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM


variable {yes : Bool}

def zeroCIDLog (k : Identity) (b : Buffers) : List Event :=
  [⟨address b.entry (cidOffset k+4),fetchWidth (address b.entry (cidOffset k+4)) (cidOffset k+4),
     [(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry (cidOffset k+6),fetchWidth (address b.entry (cidOffset k+6)) (cidOffset k+6),
     [(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry (cidOffset k+8),fetchWidth (address b.entry (cidOffset k+8)) (cidOffset k+8),
     [(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry (cidOffset k+10),fetchWidth (address b.entry (cidOffset k+10)) (cidOffset k+10),
     [(.write,cell .linuxRV b 136,8)]⟩]

theorem zeroCIDScope (k : Identity) (e : Loaded l a) : Scoped .linuxRV a.b (zeroCIDLog k a.b) := by
  have g := e.geometry
  have top : cidOffset k ≤ 856 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := cidOffset k + 4)
    (by change cidOffset k + 4 + _ ≤ 1088;have := (fw (cidOffset k+4)).2;omega)
    (fw (cidOffset k+4)).1 (singleAccess (x := (.write,cell .linuxRV a.b 112,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 112) 8 from
        .inr (g.frameWord (off := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := cidOffset k + 6)
    (by change cidOffset k + 6 + _ ≤ 1088;have := (fw (cidOffset k+6)).2;omega)
    (fw (cidOffset k+6)).1 (singleAccess (x := (.write,cell .linuxRV a.b 120,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 120) 8 from
        .inr (g.frameWord (off := 120) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := cidOffset k + 8)
    (by change cidOffset k + 8 + _ ≤ 1088;have := (fw (cidOffset k+8)).2;omega)
    (fw (cidOffset k+8)).1 (singleAccess (x := (.write,cell .linuxRV a.b 128,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 128) 8 from
        .inr (g.frameWord (off := 128) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := cidOffset k + 10)
    (by change cidOffset k + 10 + _ ≤ 1088;have := (fw (cidOffset k+10)).2;omega)
    (fw (cidOffset k+10)).1 (singleAccess (x := (.write,cell .linuxRV a.b 136,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 136) 8 from
        .inr (g.frameWord (off := 136) (by decide) (by decide))))) ?_
  exact .empty

theorem keepStore {pos n : Nat} {ptr base : Address} {d : BitVec (8*n)} :
    Retained s (storeStep base pos s ptr n d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;simp at hj
  have nx : j ≠ .nextPC := by rintro rfl;simp at hj
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]

theorem zeroCID (k : Identity) (e : Loaded l a) (c : Children RAMMachine)
    (b0 : CIDBack l a s (cidOffset k+4) cur last wire q yes) :
    ∃ t, Route engine .linuxRV a.b c ((zeroCIDLog k a.b).map Observation.step) s t ∧
      CIDBack l a t (cidOffset k+12) cur last wire q yes ∧
      cleared .linuxRV a.b (bytes a t) 4 := by
  have g := e.geometry
  have z0 := cleared.start .linuxRV a.b (bytes a s)
  have h0 := b0.loop
  have ok0 := wordSlot (a := a) g (d := 112) (by decide) (by decide)
  obtain ⟨r0,pc0⟩ := one_store8 e h0.pc (base := 2) (src := 0) (eraseOpSite0 k)
    (eraseOpDecode0 k s (e.controls _ h0.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (cell .linuxRV a.b 112) h0.sp rfl
    112 rfl rfl ok0.1 ok0.1.2.1
  let u1 := storeStep l.actualEntry (cidOffset k+4) s (a.physical (cell .linuxRV a.b 112)) 8 (0#64)
  rw [show instructionWidth (cidOffset k+4) = 2 by cases k <;> rfl] at pc0
  change At (a := a) l u1 (cidOffset k+6) at pc0
  obtain ⟨b1,z1⟩ := b0.clearWord (d := 112) e z0 (by decide) rfl pc0 keepStore
    (slot_store (s := s) (off := cidOffset k+4) (w := 0) e ok0)
  have h1 := b1.loop
  have ok1 := wordSlot (a := a) g (d := 120) (by decide) (by decide)
  obtain ⟨r1,pc1⟩ := one_store8 e h1.pc (base := 2) (src := 0) (eraseOpSite1 k)
    (eraseOpDecode1 k u1 (e.controls _ h1.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (cell .linuxRV a.b 120) h1.sp rfl
    120 rfl rfl ok1.1 ok1.1.2.1
  let u2 := storeStep l.actualEntry (cidOffset k+6) u1 (a.physical (cell .linuxRV a.b 120)) 8 (0#64)
  rw [show instructionWidth (cidOffset k+6) = 2 by cases k <;> rfl] at pc1
  change At (a := a) l u2 (cidOffset k+8) at pc1
  obtain ⟨b2,z2⟩ := b1.clearWord (d := 120) e z1 (by decide) rfl pc1 keepStore
    (slot_store (s := u1) (off := cidOffset k+6) (w := 0) e ok1)
  have h2 := b2.loop
  have ok2 := wordSlot (a := a) g (d := 128) (by decide) (by decide)
  obtain ⟨r2,pc2⟩ := one_store8 e h2.pc (base := 2) (src := 0) (eraseOpSite2 k)
    (eraseOpDecode2 k u2 (e.controls _ h2.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (cell .linuxRV a.b 128) h2.sp rfl
    128 rfl rfl ok2.1 ok2.1.2.1
  let u3 := storeStep l.actualEntry (cidOffset k+8) u2 (a.physical (cell .linuxRV a.b 128)) 8 (0#64)
  rw [show instructionWidth (cidOffset k+8) = 2 by cases k <;> rfl] at pc2
  change At (a := a) l u3 (cidOffset k+10) at pc2
  obtain ⟨b3,z3⟩ := b2.clearWord (d := 128) e z2 (by decide) rfl pc2 keepStore
    (slot_store (s := u2) (off := cidOffset k+8) (w := 0) e ok2)
  have h3 := b3.loop
  have ok3 := wordSlot (a := a) g (d := 136) (by decide) (by decide)
  obtain ⟨r3,pc3⟩ := one_store8 e h3.pc (base := 2) (src := 0) (eraseOpSite3 k)
    (eraseOpDecode3 k u3 (e.controls _ h3.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (cell .linuxRV a.b 136) h3.sp rfl
    136 rfl rfl ok3.1 ok3.1.2.1
  let t := storeStep l.actualEntry (cidOffset k+10) u3 (a.physical (cell .linuxRV a.b 136)) 8 (0#64)
  rw [show instructionWidth (cidOffset k+10) = 2 by cases k <;> rfl] at pc3
  change At (a := a) l t (cidOffset k+12) at pc3
  obtain ⟨b4,z4⟩ := b3.clearWord (d := 136) e z3 (by decide) rfl pc3 keepStore
    (slot_store (s := u3) (off := cidOffset k+10) (w := 0) e ok3)
  have steps := (((r0.path).append r1.path).append r2.path).append r3.path
  have log : [observe (address l.actualEntry (cidOffset k+4)) (cidOffset k+4) s] ++
      [observe (address l.actualEntry (cidOffset k+6)) (cidOffset k+6) u1] ++
      [observe (address l.actualEntry (cidOffset k+8)) (cidOffset k+8) u2] ++
      [observe (address l.actualEntry (cidOffset k+10)) (cidOffset k+10) u3] = zeroCIDLog k a.b := by
    rw [← e.located.entry]
    cases k <;> simp [observe,zeroCIDLog,cidOffset,cell,reg2 h0.sp,reg2 h1.sp,reg2 h2.sp,reg2 h3.sp]
  rw [log] at steps
  exact ⟨t,.block steps (zeroCIDScope k e),b4,z4⟩

end Quic.TPRead.RISCV64
