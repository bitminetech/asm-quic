import Proofs.QuicHkdfExtractRISCV64Fixed
import Proofs.QuicFinishedMacRISCV64Direct
namespace Quic.FinishedMac.RISCV64.Direct
open Quic.HkdfExtract (Argument)
open Quic.HkdfExtract.RISCV64 (Loaded)
open Quic.HkdfExtract.RISCV64.ABI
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


theorem fixed {low dst : Addr} {salt ikm : Argument} (loaded : Loaded q base s)
    (p : DirectCall base low dst s salt ikm)
    (run : ProgramExecution base s xs t) (trace : Inner base s salt ikm xs)
    (r : Reg) (hr : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  apply preserved loaded (by rcases hr with rfl | rfl <;> decide) run
  simp only [Inner,EntryTrace,Quic.HkdfExtract.count p.second,if_neg (show ¬160 < 96 + 32 by decide)] at trace
  obtain ⟨finishState,prep,finalEvents,pr,pc,_,_,_,_,fin,rfl⟩ := trace
  have fst := frontGood p.pc (Quic.HkdfExtract.count p.first) (Quic.HkdfExtract.count p.second) pr hr
  have last := endGood pc fin hr
  simp only [append,fst,last]
  simp only [p.pc,entryFinishSetupEvents,entrySuccessReturnEvents,
    entryReturnEvents,epilogueEvents,frameSlots,spillEvents,routineAddress,BitVec.add_assoc,Good,
    List.all_append,List.all_cons,List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

#print axioms fixed
end Quic.FinishedMac.RISCV64.Direct
