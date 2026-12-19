import Proofs.QuicTPWriteRISCV64Admit
import Proofs.RISCV64ResidentWord
import Proofs.QuicCloseTimerRISCV64Prefix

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

open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subvalid subinside)
open Quic.TPInt.RISCV64 (frameStack)

variable {b : Buffers} {j n : Nat} {p : Address}

structure LocalWord (b : Buffers) (p : Address) : Prop where
  aligned : p.toNat % 8 = 0
  insideStack : inside (b.scratch .linuxRV) p 8

theorem LocalWord.read (h : LocalWord b p) : canRead b p 8 :=
  ⟨by decide,h.aligned,.inr (.inr (.inr (Geometry.inStack h.insideStack)))⟩

theorem LocalWord.write (h : LocalWord b p) : canWrite b p 8 :=
  ⟨by decide,h.aligned,.inr (.inr h.insideStack)⟩

theorem LocalWord.valid (h : LocalWord a.b p) (e : Loaded l a) :
    (Region.mk p 8).Valid := subvalid e.geometry.scratch h.insideStack

theorem Loaded.childBase (e : Loaded l a) :
    frameStack (a.b.childSP .linuxRV) = frameBase a.b := e.geometry.stackLayout.1

theorem Loaded.lower (e : Loaded l a) :
    (frameBase a.b).toNat + 192 = (a.b.fp .linuxRV).toNat := by
  have u := e.geometry.stackLayout.2
  rw [e.geometry.stackLayout.1] at u
  exact u

theorem Loaded.inFrame (e : Loaded l a) (fit : j+n ≤ 192) (pos : 0 < n) :
    inside (a.b.scratch .linuxRV) (temp a.b j) n ∧
    (temp a.b j).toNat = (frameBase a.b).toNat + j := by
  have sub : j+n ≤ (a.b.scratch .linuxRV).size := Nat.le_trans fit (by change 192 ≤ 368; decide)
  exact ⟨inside_offset e.geometry.scratch sub pos,offset_nat e.geometry.scratch sub pos⟩

theorem Loaded.localSlot (e : Loaded l a) (fit : j+8 ≤ 192) (al : j % 8 = 0) :
    LocalWord a.b (temp a.b j) := by
  obtain ⟨placed,nat⟩ := e.inFrame fit (by decide)
  refine ⟨?_,placed⟩
  have := e.lower
  have := e.geometry.fp_aligned
  omega

theorem Loaded.localField (e : Loaded l a) (fit : j+8 ≤ 64) (al : j % 8 = 0) :
    LocalWord a.b (field .linuxRV a.b j) :=
  let f := e.geometry.workFit fit (by decide) al
  ⟨f.2.2,f.1⟩

theorem PlatformFrame.change (h : PlatformFrame a s) (r : Register) (v : RegisterType r)
    (ok : platformReg r) : PlatformFrame a (put s r v) := by
  refine ⟨?_,h.ram,h.retains⟩
  intro q hq
  have ne : q ≠ r := fun same => hq (same.symm ▸ ok)
  rw [read_put_other _ _ _ _ ne]
  exact h.regs q hq

theorem PlatformFrame.pc (h : PlatformFrame a s) (v : Address) :
    PlatformFrame a (put s .PC v) := h.change _ _ (by simp [platformReg,volatileReg,ScratchRegister])

theorem PlatformFrame.next (h : PlatformFrame a s) (v : Address) :
    PlatformFrame a (put s .nextPC v) := h.change _ _ (by simp [platformReg,volatileReg,ScratchRegister])

theorem PlatformFrame.retain (h : PlatformFrame a s) (f : ResidentFrame a.footprint s t) :
    PlatformFrame a t :=
  ⟨fun r hr => (h.regs r hr).trans (f.regs r (fun tmp => hr (.inl (.inl tmp)))),
    fun i hi => (h.ram i hi).trans (f.ram i hi), h.retains.trans f.retains⟩

theorem LocalWord.free (h : LocalWord a.b p) (e : Loaded l a) :
    ∀ i < 8, ¬ a.footprint (a.physical p + BitVec.ofNat 64 i).toNat := by
  intro i hi
  rw [← e.writeLinear _ _ h.write i hi]
  exact e.writesApart _ _ h.write i hi

theorem PlatformFrame.word (h : PlatformFrame a s) (e : Loaded l a) (w : LocalWord a.b p)
    (value : Address) : PlatformFrame a (patchWord s (a.physical p) value) :=
  h.retain (resident_patchWord _ _ _ _ (w.free e))

theorem PlatformFrame.byte (h : PlatformFrame a s) (e : Loaded l a) (w : canWrite a.b p 1)
    (value : BitVec 8) : PlatformFrame a (patchRAM s (a.physical p) value) := by
  have sep : ¬ a.footprint (a.physical p).toNat := by
    simpa using e.writesApart _ _ w 0 (by decide)
  have fr := frame_patch a.footprint s (a.physical p) value sep
  exact h.retain ⟨fr.1,fr.2,RetainsRAM.patchByte _ _ _⟩

theorem Environment.fetch {off : Nat} (z : Environment a) (h : PlatformFrame a s)
    (fit : off < 368) (even : off % 2 = 0) :
    ∃ m, InitialFetchGranules m s (a.b.child .integer + BitVec.ofNat 64 off)
      (TPInt.RISCV64.halfword off) (TPInt.RISCV64.halfword (off+2)) :=
  ⟨_,z.bodyFetch _ h _ fit even⟩

theorem Environment.even {off : Nat} (z : Environment a) (al : off % 2 = 0) :
    Sail.BitVec.access (a.b.child .integer + BitVec.ofNat 64 off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.TPWrite.RISCV64
