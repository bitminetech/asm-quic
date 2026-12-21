import Proofs.QuicOnAckRISCV64TidyValues
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.RingTidy.RISCV64 (Call prefixStage prefixNext ScanFrame ScanScratch scanPC)
open Quic.DetectLoss.Registered (Ring)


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

theorem TidyStart.prefix (h : TidyStart a r n m slots s) :
    PlatformFrame a (tidyCall a s).prefix :=
  let c := tidyCall a s
  ((h.frame.platform.advance c.base .x12 c.capacity
    (by simp [platformReg,volatileReg,ScratchRegister])).advance (c.base+2) .x13 c.head
    (by simp [platformReg,volatileReg,ScratchRegister])).advance (c.base+2+2) .x14 c.count
    (by simp [platformReg,volatileReg,ScratchRegister])

theorem TidyStart.scanFrame (h : TidyStart a r n m slots s) (sf : ScanFrame (tidyCall a s).prefix t) :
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

theorem TidyStart.scanGrant (h : TidyStart a r n m slots s) (e : Loaded l a) (z : TidyEnv a) :
    let c := tidyCall a s
    RingTidy.RISCV64.ScanPlatform c.mapping c.prefix c.base c.records c.capacity := by
  have align := z.aligned
  refine ⟨fun t sf i _ => z.fetch s t h.frame.platform (h.scanFrame sf) i,?_,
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
    have rd : canRead a.b (infoWord a.b r i) 8 := ⟨by decide,al,.inl area⟩
    have f := h.scanFrame sf
    have ok := z.read t f _ rd
    have eq : mapping a t = (tidyCall a s).mapping := by
      have mem : t.mem = s.mem := sf.2
      change mapping a t = mapping a s
      unfold mapping Quic.HeapFree.RISCV64.mappedRead
      rw [mem]
    rw [eq] at ok
    exact ⟨ok,al,(e.reads t f _ _ rd).2.2.1,(z.mode _ f).1,(e.live _ f).2.2.2.1,(z.mode _ f).2⟩

end Quic.OnAck.RISCV64
