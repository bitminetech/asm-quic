import Proofs.QuicTPWriteRISCV64Writer
import Proofs.QuicTPIntRISCV64WriterBridge

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (submem subvalid)

variable {i : Fin 3} {x dst : Address}

def bridging (a : Invocation) (s : RAMMachine) (i : Fin 3) (x dst : Address) :=
  bridgeFinish s (a.b.child .integer) i (operands a x dst)

def writerStart (a : Invocation) (s : RAMMachine) (i : Fin 3) (x dst : Address) :=
  afterCall (writing a (bridging a s i x dst) i x dst 7) (a.b.child .integer) (writerCallIndex i)

theorem StageStart.writerEntry (h : StageStart a i s x dst) (e : Loaded l a) (z : Environment a) :
    WriterSetupEntry (bridging a s i x dst) (a.b.child .integer) i (operands a x dst) := by
  obtain ⟨_,_,pc,sp,val,ptr,_⟩ := writer_bridge_equal _ _ _ _ (h.bridge e z)
  have platform := (h.frame.bridge (a.b.child .integer) i (operands a x dst)).writerSetup e z i x dst
  exact ⟨pc,sp,val,ptr,platform.alignment,platform.valWrite,platform.capWrite,platform.dstWrite,platform.fetch⟩

theorem StageStart.writerFrame (h : StageStart a i s x dst) (e : Loaded l a) :
    PlatformFrame a (writerStart a s i x dst) :=
  ((h.frame.bridge _ _ _).writingFrame e i x dst 7).nested _ _

theorem Loaded.tempApart (e : Loaded l a) {j m n : Nat}
    (left : j+8 ≤ m) (right : m+n ≤ 192) (pos : 0 < n) :
    (Region.mk (temp a.b j) 8).Disjoint ⟨temp a.b m,n⟩ := by
  have v := (e.inFrame (j := j) (n := 8) (by omega) (by decide)).2
  have t := (e.inFrame right pos).2
  intro p hp hq
  simp only [Region.Contains] at hp hq
  omega

theorem LocalWord.sep (e : Loaded l a) {p q : Address} (u : LocalWord a.b p) (v : LocalWord a.b q)
    (apart : (Region.mk p 8).Disjoint ⟨q,8⟩) : Separate (a.physical p) (a.physical q) := by
  intro j hj k hk bad
  rw [← e.writeLinear p _ u.write _ hj,← e.writeLinear q _ v.write _ hk] at bad
  exact apartBytes (u.valid e) (v.valid e) apart j hj k hk
    (e.writeInjective _ _ _ u.write j hj (BitVec.eq_of_toNat_eq bad))

theorem LocalWord.projects (e : Loaded l a) {p : Address} (u : LocalWord a.b p)
    (live : ∀ j < 8, (s.mem[(a.physical p + BitVec.ofNat 64 j).toNat]?).isSome) :
    Projects (mapping a s) s p (a.physical p) := by
  intro j hj
  obtain ⟨byte,eq⟩ := Option.isSome_iff_exists.mp (live j hj)
  change _ = some ((s.mem[(a.physical (p+BitVec.ofNat 64 j)).toNat]?).getD 0)
  rw [e.writeLinear _ _ u.write _ hj,eq]
  rfl

theorem Loaded.valueCapacity (e : Loaded l a) :
    Separate (a.physical (temp a.b 144)) (a.physical (temp a.b 152)) :=
  LocalWord.sep e (e.localSlot (by decide) (by decide)) (e.localSlot (by decide) (by decide))
    (e.tempApart (by decide) (by decide) (by decide))

theorem Loaded.valueCursor (e : Loaded l a) :
    Separate (a.physical (temp a.b 144)) (a.physical (temp a.b 176)) :=
  LocalWord.sep e (e.localSlot (by decide) (by decide)) (e.localSlot (by decide) (by decide))
    (e.tempApart (by decide) (by decide) (by decide))

theorem Loaded.capacityCursor (e : Loaded l a) :
    Separate (a.physical (temp a.b 152)) (a.physical (temp a.b 176)) :=
  LocalWord.sep e (e.localSlot (by decide) (by decide)) (e.localSlot (by decide) (by decide))
    (e.tempApart (by decide) (by decide) (by decide))

theorem StageStart.project (h : StageStart a i s x dst) (e : Loaded l a) (z : Environment a) :
    let q := writerStart a s i x dst
    Projects (mapping a q) q (temp a.b 144) (a.physical (temp a.b 144)) ∧
    Projects (mapping a q) q (temp a.b 152) (a.physical (temp a.b 152)) := by
  let q := writerStart a s i x dst
  have memory : q.mem = (patchWord (patchWord (patchWord (bridging a s i x dst)
      (a.physical (temp a.b 144)) x) (a.physical (temp a.b 152)) 8)
      (a.physical (temp a.b 176)) dst).mem :=
    (writer_setup_equal _ _ _ _ (h.writerEntry e z)).2.2.2.2.2.2.2
  constructor
  · apply LocalWord.projects e (e.localSlot (j := 144) (by decide) (by decide))
    intro j hj
    rw [memory,patchWord_outside _ _ _ _ (e.valueCursor j hj),
      patchWord_outside _ _ _ _ (e.valueCapacity j hj),patchWord_byte _ _ _ _ hj]
    rfl
  · apply LocalWord.projects e (e.localSlot (j := 152) (by decide) (by decide))
    intro j hj
    rw [memory,patchWord_outside _ _ _ _ (e.capacityCursor j hj),patchWord_byte _ _ _ _ hj]
    rfl

end Quic.TPWrite.RISCV64
