import Proofs.QuicHkdfExtractRISCV64FixedHash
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


theorem cancel (base d : Addr) : base+d-base=d := by bv_omega

theorem append {ys : List (List Access)} : Good base r (xs ++ ys) ↔ Good base r xs ∧ Good base r ys := by
  simp only [Good,List.all_append,Bool.and_eq_true]

def copySites (pc : Addr) : List Addr :=
  let body := pc + 6#64
  let cycle := [pc, pc + 2#64, body, body + 4#64, body + 8#64, body + 10#64, body + 12#64, body + 14#64]
  cycle ++ cycle ++ cycle ++ cycle ++ [pc, pc + 2#64, pc + 22#64]

theorem copyGood (pc src dest : Addr) :
    Good base r (copyPayloadEvents pc src dest 32) ↔
      (copySites pc).all (fun a => guardAt (a-base) r) = true := by rfl

theorem keyGood {k : ByteList} (pc : s.pc = routineAddress base key)
    (len : k.bytes.size = 32) (h : KeyTrace base s k xs) (hr : r = 3#5 ∨ r = 4#5) :
    Good base r xs := by
  simp only [KeyTrace,len,if_neg (show ¬64 < 32 by decide)] at h
  rw [h]
  simp only [append,copyGood]
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl, List.map_cons,List.map_nil,copySites,keyPrefixEvents,shortKeySetupEvents,keyExitEvents,
    prologueEvents,epilogueEvents,keyTestEvents,keyArgumentEvents,keyClearEvents,frameSlots,
    spillEvents,pc,routineAddress,BitVec.add_assoc,Good,List.all_append,List.all_cons,
    List.all_nil,check,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

end Quic.HkdfExtract.RISCV64.ABI
