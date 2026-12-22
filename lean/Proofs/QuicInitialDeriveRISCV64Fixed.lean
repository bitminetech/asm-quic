import Proofs.QuicInitialDeriveRISCV64Link
import Proofs.QuicHkdfExtractRISCV64FixedKey
namespace Quic.InitialDerive.RISCV64.ABI
open Quic.HkdfExtract.RISCV64 (Loaded)
open Quic.HkdfExtract.RISCV64.ABI (Good append check cancel guardAt hashGood preserved)
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Quic.TlsHash.RISCV64.Native (Scope)
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

variable {q : Scope} {base : Addr} {s t : CPU} {xs : List (List Access)} {r : Reg}

open Crypto.HKDFSHA256.RISCV64
open Crypto.Reference (ByteList)


theorem loopGood (word : Bool) (pc src dest : Addr) (n : Nat)
    (body : ∀ x y, Good base r (copyCycleEvents word pc x y false))
    (last : Good base r (copyCycleEvents word pc 0 0 true)) :
    Good base r (copyLoopEvents word pc src dest n) := by
  refine append.mpr ⟨?_,last⟩
  induction n with
  | zero => rfl
  | succ n ih => exact append.mpr ⟨ih,body _ _⟩

def cycleSites (word : Bool) (pc : Addr) (exits : Bool) : List Addr :=
  let start := if word then [pc,pc+2#64] else [pc]
  let b := pc + (if word then 6#64 else 4#64)
  start ++ if exits then [] else [b,b+4#64,b+8#64,b+10#64,b+12#64,b+14#64]

theorem cycleCheck (word : Bool) (pc x y : Addr) (exits : Bool) :
    Good base r (copyCycleEvents word pc x y exits) ↔
    (cycleSites word pc exits).all (fun a => guardAt (a-base) r) = true := by
  cases word <;> cases exits <;> rfl

theorem copyGood (pc src dest : Addr) (n : Nat)
    (site : pc = routineAddress base key + 0x54#64 ∨ pc = routineAddress base entry + 0xda#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (copyPayloadEvents pc src dest n) := by
  unfold copyPayloadEvents
  refine append.mpr ⟨loopGood _ _ _ _ _ ?_ ?_,loopGood _ _ _ _ _ ?_ ?_⟩
  all_goals
    try intro x y
    rw [cycleCheck]
    rcases site with rfl|rfl <;>
      simp only [cycleSites,
        routineAddress,BitVec.add_assoc,List.all_append,List.all_cons,List.all_nil,
        cancel,Bool.false_eq_true,↓reduceIte] <;>
      rcases hr with rfl | rfl <;> decide +kernel

theorem keyGood {k : ByteList} (pc : s.pc = routineAddress base key)
    (len : k.bytes.size = 20) (h : KeyTrace base s k xs) (hr : r = 3#5 ∨ r = 4#5) :
    Good base r xs := by
  simp only [KeyTrace,len,if_neg (show ¬64 < 20 by decide)] at h
  rw [h]
  simp only [append,copyGood _ _ _ _ (.inl rfl) hr]
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl, List.map_cons,List.map_nil,keyPrefixEvents,shortKeySetupEvents,keyExitEvents,
    prologueEvents,epilogueEvents,keyTestEvents,keyArgumentEvents,keyClearEvents,frameSlots,
    spillEvents,pc,routineAddress,BitVec.add_assoc,Good,List.all_append,List.all_cons,
    List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem frontGood {k m : ByteList} (pc : s.pc = routineAddress base entry)
    (lk : k.bytes.size = 20)
    (h : EntryPreparationTrace base s k m 128 xs) (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  obtain ⟨called,following,keys,loc,_,_,_,hk,_,_,_,rfl⟩ := h
  have ok := keyGood loc lk hk hr
  simp only [append,ok,entryInnerEvents,copyGood _ _ _ _ (.inr rfl) hr]
  simp only [entryBeforeKeyEvents,entryFrontEvents,capacityEvents,guardEvents,
    prologueEvents,frameSlots,spillEvents,innerHeaderEvents,innerMaskEvents,padEvents,
    List.map_nil,List.map_cons,padWordEvents,messageCopySetupEvents,pc,routineAddress,BitVec.add_assoc,Good,
    List.all_append,List.all_cons,List.all_nil,check,cancel,
    if_neg (show ¬(BitVec.ofNat 64 128).toNat < 96 by decide)]
  rcases hr with rfl | rfl <;> decide +kernel

theorem endGood {m : ByteList} {k : Crypto.Reference.HmacKeyBlock}
    (pc : s.pc = routineAddress base Crypto.HMACSHA256.RISCV64.finish) (h : FinishTrace base s m k xs)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  obtain ⟨outer,n,ha,hb,_,_,_,rfl⟩ := h
  have reg : r ∈ untouchedABIRegs := by rcases hr with rfl | rfl <;> decide
  simp only [append,hashGood ha reg,hashGood hb reg]
  simp only [finishInnerSetupEvents,finishHeaderEvents,finishMaskEvents,finishOuterSetupEvents,
    prologueEvents,epilogueEvents,frameSlots,spillEvents,padEvents,List.map_nil,List.map_cons,padWordEvents,pc,routineAddress,
    BitVec.add_assoc,Good,List.all_append,List.all_cons,List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem fixed {low dst : Addr} {ikm : List UInt8} (loaded : Loaded q base s)
    (p : Extract.Prepared base low dst s salt ikm)
    (run : ProgramExecution base s (events base s xs) t) (trace : Extract.Inner base s ikm xs)
    (r : Reg) (hr : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  apply preserved loaded (by rcases hr with rfl | rfl <;> decide) run
  have size := p.second
  simp only [Extract.Inner,EntryTrace,blockSize,if_neg (show ¬128 < 96 + ikm.length by omega)] at trace
  obtain ⟨finishState,prep,finalEvents,pr,pc,_,_,_,_,fin,rfl⟩ := trace
  have fst := frontGood rfl (by rw [blockSize];rfl) pr hr
  have last := endGood pc fin hr
  simp only [events,append,fst,last]
  simp only [extractEntryEvents,extractReturnEvents,entryFinishSetupEvents,entrySuccessReturnEvents,
    entryReturnEvents,epilogueEvents,frameSlots,spillEvents,routineAddress,BitVec.add_assoc,Good,
    List.all_append,List.all_cons,List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

#print axioms fixed
end Quic.InitialDerive.RISCV64.ABI
