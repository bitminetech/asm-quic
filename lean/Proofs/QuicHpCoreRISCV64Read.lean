import Proofs.QuicHpCoreRISCV64Staging
noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def counterLog (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
    [quiet base 28,touch base 30 false (sample s) 8,touch base 34 false (sample s+8) 8,
     touch base 38 true (slot s 24) 8,touch base 40 true (slot s 25) 8]

def counterWords (p : Placement) (s : RAMMachine) :=
  [(25,rd p s (offset (sample s) 8)),(24,rd p s (offset (sample s) 0))]

theorem stageSample (e : Entry p base s perm) :
    ∃ t, Path base s (counterLog base s) t ∧ Staging p base s t 42 (counterWords p s) := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,b⟩ := h.pos.addReg e (zero _) h.maskPtr (.inl rfl) (.inr (valid 12 (by decide)))
    18 (valid 18 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 b
  have mem : Local p s a := ⟨h.init,h.slots,h.same e⟩
  have f : Staging p base s (set a (offset base 30) 18 (mask s)) 30 [] :=
    ⟨b,mem.setReg b,carried b h.sp (by decide),carried b h.keyPtr (by decide),written b (by decide),
      fun _ _ bad => absurd bad (List.not_mem_nil)⟩
  have sample1 := carried b h.samplePtr (by decide)
  obtain ⟨p30,c⟩ := f.atPC.load8 e sample1 (.inr (valid 11 (by decide))) 5 (valid 5 (by decide))
    0 site30 (d:=offset (sample s) 0) rfl (sampleGrant e (by decide) (by decide))
    (alignedOffset _ e.buffers.sampleAligned 0 (by decide))
  have first := f.memory.readSample e (i:=0) (by decide)
  unfold rd at first
  rw [first] at p30 c
  have g := f.update c (by decide) (by decide) (by decide)
  have sample2 := carried c sample1 (by decide)
  obtain ⟨p34,d⟩ := g.atPC.load8 e sample2 (.inr (valid 11 (by decide))) 6 (valid 6 (by decide))
    8 site34 (d:=offset (sample s) 8) rfl (sampleGrant e (by decide) (by decide))
    (alignedOffset _ e.buffers.sampleAligned 8 (by decide))
  have second := g.memory.readSample e (i:=8) (by decide)
  unfold rd at second
  rw [second] at p34 d
  have l := g.update d (by decide) (by decide) (by decide)
  have w5 := carried d (written c (by decide)) (by decide)
  have w6 := written d (by decide)
  obtain ⟨p38,u⟩ := l.storeWord (i:=24) e w5 (.inr (valid 5 (by decide))) site38
    (by decide) (by decide) (by simp)
  obtain ⟨p40,v⟩ := u.storeWord (i:=25) e w6.stored (.inr (valid 6 (by decide))) site40
    (by decide) (by decide) (by simp)
  simp only [observe, reg11 sample1] at p30
  simp only [observe, reg11 sample2] at p34
  simp only [observe, reg2 l.sp] at p38
  simp only [observe, reg2 u.sp] at p40
  exact ⟨_,run.trans (p28.trans (p30.trans (p34.trans (p38.trans p40)))),v⟩

#print axioms stageSample

end Quic.HpCore.RISCV64
