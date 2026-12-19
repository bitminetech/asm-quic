import Proofs.QuicOnLossTimerRISCV64TidyValues
import Expected.QuicOnLossTimerRISCV64TidyEnv
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.RingTidy.RISCV64 (Call prefixStage prefixNext ScanFrame ScanScratch scanPC)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}

theorem PlatformFrame.set (f : PlatformFrame a s) (x : Register) (v : RegisterType x)
    (ok : platformReg x) : PlatformFrame a (put s x v) := by
  refine ⟨?_,f.ram,f.retains⟩
  intro j fixed
  have ne : j ≠ x := fun eq => fixed (eq.symm ▸ ok)
  rw [read_put_other _ _ _ _ ne]
  exact f.regs _ fixed

theorem PlatformFrame.stage (f : PlatformFrame a s) (pc : Address) :
    PlatformFrame a (prefixStage s pc) :=
  f.set .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])

theorem PlatformFrame.advance (f : PlatformFrame a s) (pc : Address) (x : Register)
    (v : RegisterType x) (ok : platformReg x) : PlatformFrame a (prefixNext s pc x v) :=
  ((f.stage pc).set x v ok).set .PC _ (by simp [platformReg,volatileReg,ScratchRegister])

theorem TidyStart.prefix (h : TidyStart a r n m s) :
    PlatformFrame a (tidyCall a s).prefix :=
  let c := tidyCall a s
  ((h.framed.1.platform.advance c.base .x12 c.capacity
    (by simp [platformReg,volatileReg,ScratchRegister])).advance (c.base+2) .x13 c.head
    (by simp [platformReg,volatileReg,ScratchRegister])).advance (c.base+2+2) .x14 c.count
    (by simp [platformReg,volatileReg,ScratchRegister])

theorem TidyStart.scanFrame (h : TidyStart a r n m s) (sf : ScanFrame (tidyCall a s).prefix t) :
    PlatformFrame a t := by
  have f := h.prefix
  refine ⟨?_,?_,?_⟩
  · intro j fixed
    apply (f.regs _ fixed).trans
    apply Eq.symm
    apply sf.1
    intro bad
    rcases bad with rfl|rfl|rfl|rfl|rfl <;> apply fixed <;>
      simp [platformReg,volatileReg,ScratchRegister]
  · rw [sf.2];exact f.ram
  · unfold RetainsRAM at *
    rw [sf.2];exact f.retains

theorem TidyStart.scanGrant (h : TidyStart a r n m s) (e : Loaded load a) (z : TidyEnv a) :
    let c := tidyCall a s
    RingTidy.RISCV64.ScanPlatform c.mapping c.prefix c.base c.records c.capacity := by
  have align : (a.b.child .tidy).toNat % 4 = 0 := by
    have eq : (callSite .linuxRV 2).kind = .tidy := rfl
    rw [← eq,e.located.child,(a.calls 2).entryIdentity,(e.link 2).1,
      (a.calls 2).elfFixed (.inr (.inr rfl))]
    rfl
  refine ⟨fun t sf i _ => z.fetch s t h.framed.1.platform (h.scanFrame sf) i,?_,
    fun t sf => (e.live t (h.scanFrame sf)).2.2.2.2.1,
    fun t sf => (e.live t (h.scanFrame sf)).2.2.2.2.2,?_⟩
  · intro j even
    change Sail.BitVec.access (a.b.child .tidy + BitVec.ofNat 64 j) 0 = 0#1
    apply halfword_aligned_of_toNat
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro t v sf whereAt _ _
    obtain ⟨i,hi,rfl⟩ := whereAt
    rw [h.pointers.2.1]
    rw [(h.dimensions e).1] at hi
    obtain ⟨area,al⟩ := h.shape.address e.geometry hi
    have rd : canRead a.b (infoWord a.b r i) 8 := ⟨by decide,al,.inr (.inl area)⟩
    have f := h.scanFrame sf
    have ok := z.read t f _ rd
    have eq : mapping a t = (tidyCall a s).mapping := by
      have mem : t.mem = s.mem := sf.2
      change mapping a t = mapping a s
      unfold mapping Quic.HeapFree.RISCV64.mappedRead
      rw [mem]
    rw [eq] at ok
    exact ⟨ok,al,(e.reads t f _ _ rd).2.2.1,(z.mode _ f).1,(e.live _ f).2.2.2.1,(z.mode _ f).2⟩

end Quic.OnLossTimer.RISCV64
