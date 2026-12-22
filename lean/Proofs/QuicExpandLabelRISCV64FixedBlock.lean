import Proofs.QuicExpandLabelRISCV64Sites

namespace Quic.ExpandLabel.RISCV64.ABI
open Crypto.RISCV64 Crypto.Reference
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers ExpandRoom expand_room_of_status)
open Quic.HkdfExtract.RISCV64.ABI

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {base : Addr} {s t u : CPU} {xs : List (List Access)} {r : Reg}
variable {b : ExpandBuffers} {prk msg : ByteList} {n j : Nat}

theorem innerSafe (inv : LoopInvariant base b s t prk msg n j)
    (room : ExpandRoom b msg n) (more : j < hkdfBlockCount n)
    (h : InnerObservations base b s t msg j xs) (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  have openPC : (loopState t).pc = routineAddress base expand + 0xd6#64 := by
    simpa only [if_pos more] using inv.guard_path room (Nat.le_of_lt more)
  have counterLt := hkdfCounter_bound n j room.lengthBound ((hkdfMoreBlocks n j).mpr more)
  have count : (loopState t).reg 22 = 1#64 ↔ j = 0 := by
    change t.reg 22#5 = _ ↔ _
    rw [inv.counter]
    constructor
    · intro eq
      have value := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
      change j + 1 = 1 at value
      omega
    · rintro rfl
      rfl
  have tagged : (tagState (loopState t)).pc = routineAddress base expand +
      (if j = 0 then 0xe6#64 else 0xfc#64) := by
    change (loopState t).pc + BitVec.ofNat 64 (if (loopState t).reg 22 = 1#64 then 16 else 38) = _
    simp only [openPC,BitVec.add_assoc,count]
    split <;> rfl
  rw [h.shape,append,append,append,append]
  refine ⟨⟨⟨⟨loopSafe inv.pc hr,tagSafe openPC hr⟩,?_⟩,?_⟩,?_⟩
  · split <;> rename_i test
    · exact firstHeaderSafe (by simpa only [if_pos test] using tagged) hr
    · exact laterHeaderSafe (by simpa only [if_neg test] using tagged) hr
  · split
    · rfl
    · rename_i test
      apply previousSafe _ hr
      change (tagState (loopState t)).pc + 14#64 = _
      rw [tagged,if_neg test,BitVec.add_assoc];rfl
  · simp only [padEvents,List.map_cons,List.map_nil,padWordEvents,routineAddress,BitVec.add_assoc,
      Good,List.all_append,List.all_cons,List.all_nil,check,cancel]
    rcases hr with rfl|rfl <;> decide +kernel

theorem outputSafe (inv : LoopInvariant base b s t prk msg n j) (room : ExpandRoom b msg n)
    (more : j < hkdfBlockCount n) (d : DigestReady base b s t u prk msg n j)
    (h : OutputTrace base b s u n j xs) (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  have bound : n ≤ 8160 := room.lengthBound
  have hasRoom := (hkdfMoreBlocks n j).mpr more
  have len := (d.kept ⟨2, by decide⟩).trans inv.lengthValue
  have emitted := (d.kept ⟨5, by decide⟩).trans inv.produced
  have diff : u.reg 21#5 - u.reg 24#5 = BitVec.ofNat 64 (n - 32 * j) := by
    rw [show u.reg 21#5 = BitVec.ofNat 64 n from len, show u.reg 24#5 = BitVec.ofNat 64 (32 * j) from emitted]
    exact BitVec.ofNat_sub_ofNat_of_le n (32 * j) (by omega) (Nat.le_of_lt hasRoom)
  have atStage : (amountState u).pc = routineAddress base expand +
      (if n - 32 * j < 32 then 0x190#64 else 0x18e#64) := by
    change u.pc + BitVec.ofNat 64 (if (u.reg 21#5 - u.reg 24#5).toNat < 32 then 14 else 12) = _
    rw [diff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),d.pc,BitVec.add_assoc]
    split <;> rfl
  rw [h.shape,h.arguments.shape,append,append,append,append]
  refine ⟨⟨⟨⟨amountSafe d.pc hr,?_⟩,?_⟩,copySafe (.inr rfl) hr _ _ _⟩,stepSafe h.endPC hr⟩
  · split
    · rfl
    · rename_i test
      exact capAmountSafe (by simpa only [if_neg test] using atStage) hr
  · apply outputAddressesSafe _ hr
    split
    · rename_i test
      simpa only [if_pos test] using atStage
    · rename_i test
      change (amountState u).pc + 2#64 = _
      rw [atStage,if_neg test,BitVec.add_assoc];rfl

theorem blockSafe (inv : LoopInvariant base b s t prk msg n j) (room : ExpandRoom b msg n)
    (more : j < hkdfBlockCount n) (h : BlockTrace base b s t prk msg n j xs)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  rw [h.shape,append,append,append]
  exact ⟨⟨innerSafe inv room more h.inputTrace hr,
    finishCallSafe h.formatted.pc hr,endGood rfl h.hmacTrace hr⟩,
    outputSafe inv room more h.finished h.outputTrace hr⟩

end Quic.ExpandLabel.RISCV64.ABI
