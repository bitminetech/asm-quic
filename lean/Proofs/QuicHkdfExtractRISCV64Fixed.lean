import Proofs.QuicHkdfExtractRISCV64FixedKey
namespace Quic.HkdfExtract.RISCV64.ABI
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


theorem frontGood {k m : ByteList} (pc : s.pc = routineAddress base entry)
    (lk : k.bytes.size = 32) (lm : m.bytes.size = 32)
    (h : EntryPreparationTrace base s k m 160 xs) (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  obtain ⟨called,following,keys,loc,_,_,_,hk,_,_,_,rfl⟩ := h
  have ok := keyGood loc lk hk hr
  simp only [append,ok,entryInnerEvents,lm,copyGood]
  simp only [copySites,entryBeforeKeyEvents,entryFrontEvents,capacityEvents,guardEvents,
    prologueEvents,frameSlots,spillEvents,innerHeaderEvents,innerMaskEvents,padEvents,
    List.map_nil,List.map_cons,padWordEvents,messageCopySetupEvents,pc,routineAddress,BitVec.add_assoc,Good,
    List.all_append,List.all_cons,List.all_nil,check,cancel,
    if_neg (show ¬(BitVec.ofNat 64 160).toNat < 96 by decide)]
  rcases hr with rfl | rfl <;> decide +kernel

theorem endGood {m : ByteList} {k : Crypto.Reference.HmacKeyBlock}
    (pc : s.pc = routineAddress base finish) (h : FinishTrace base s m k xs)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r xs := by
  obtain ⟨outer,n,ha,hb,_,_,_,rfl⟩ := h
  have reg : r ∈ untouchedABIRegs := by rcases hr with rfl | rfl <;> decide
  simp only [append,hashGood ha reg,hashGood hb reg]
  simp only [finishInnerSetupEvents,finishHeaderEvents,finishMaskEvents,finishOuterSetupEvents,
    prologueEvents,epilogueEvents,frameSlots,spillEvents,padEvents,List.map_nil,List.map_cons,padWordEvents,pc,routineAddress,
    BitVec.add_assoc,Good,List.all_append,List.all_cons,List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem fixed {low dst : Addr} {salt ikm : Argument} (loaded : Loaded q base s)
    (p : Prepared base low dst s salt ikm)
    (run : ProgramExecution base s (events base s xs) t) (trace : Inner base s salt ikm xs)
    (r : Reg) (hr : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  apply preserved loaded (by rcases hr with rfl | rfl <;> decide) run
  simp only [Inner,EntryTrace,count p.second,if_neg (show ¬160 < 96 + 32 by decide)] at trace
  obtain ⟨finishState,prep,finalEvents,pr,pc,_,_,_,_,fin,rfl⟩ := trace
  have fst := frontGood rfl (count p.first) (count p.second) pr hr
  have last := endGood pc fin hr
  simp only [events,append,fst,last]
  simp only [extractEntryEvents,extractReturnEvents,entryFinishSetupEvents,entrySuccessReturnEvents,
    entryReturnEvents,epilogueEvents,frameSlots,spillEvents,routineAddress,BitVec.add_assoc,Good,
    List.all_append,List.all_cons,List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

#print axioms fixed
end Quic.HkdfExtract.RISCV64.ABI
