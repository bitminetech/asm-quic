import Proofs.QuicRecvPNARM64Callee

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

namespace Insert
open Quic.RangeInsert.ARM64

def entryTrace (base space indexPtr packetPtr : Address) (count : Word) (index : Nat) : List Event :=
    [event base 0 (some (.read (space + 72))), event base 1 (some (.read indexPtr)),
      event base 2, event base 3] ++
    (if 12 < count.toNat then [event base 30, event base 31]
     else [event base 4, event base 5] ++
      (if count.toNat < index then [event base 30, event base 31]
       else [event base 6, event base 7] ++
        (if index = 12 then [event base 28, event base 29]
         else [event base 8, event base 9] ++
          (if count.toNat < 12 then [] else [event base 10]) ++
          [event base 11 (some (.read packetPtr)), event base 12, event base 13])))

def trace (base space indexPtr packetPtr : Address) (count : Word) (index : Nat) : List Event :=
  let entry := entryTrace base space indexPtr packetPtr count index
  if count.toNat ≤ 12 ∧ index ≤ count.toNat ∧ index < 12 then
    let cursor := (if count.toNat < 12 then count else count - 1).toNat
    entry ++ loopTrace base space cursor (cursor - index) ++ exitTrace base (rangeAddr space index) space
  else entry

theorem trace_actual (base : Address) (s : State) :
    callTrace base s = trace base (ARM64.w s 0) (ARM64.w s 1) (ARM64.w s 2)
      (entryCount s) (entryIndex s).toNat := rfl

end Insert

namespace Remove
open Quic.RangeRemove.ARM64

def entryTrace (base space indexPtr : Address) (count index : Nat) : List Event :=
    [event base 0 (some (.read (space + 72))), event base 1 (some (.read indexPtr)), event base 2] ++
      (if 12 < count then event base 3 :: rejectTrace base
       else if count ≤ index then [event base 3, event base 4, event base 5] ++ rejectTrace base
       else [event base 3, event base 4, event base 5, event base 6])

def trace (base space indexPtr : Address) (count index : Nat) : List Event :=
  let entry := entryTrace base space indexPtr count index
  if count ≤ 12 ∧ index < count then entry ++ loopTrace base space index (count - 1 - index) ++ exitTrace base space
  else entry

theorem trace_actual (base : Address) (s : State) :
    callTrace base s = trace base (ARM64.w s 0) (ARM64.w s 1) (count s).toNat (index s).toNat := rfl

end Remove

def insertTrace {os : OS} (l : Load os.profile) (fp space : Address) (count : Word) (index : Nat) :
    List Access :=
  insertMarshalEvents l.actualEntry fp ++ plain l.actualEntry 220 ::
    (Insert.trace (Linked.insertEntry l) space (addr fp 96) (addr fp 104) count index).map insertAccess

def removeTrace {os : OS} (l : Load os.profile) (fp space : Address) (count index : Nat) :
    List Access :=
  (removeMarshalEvents l.actualEntry fp ++ plain l.actualEntry 152 ::
    (Remove.trace (Linked.removeEntry l) space (addr fp 96) count index).map removeAccess) ++
      [plain l.actualEntry 156]

end Quic.RecvPN.ARM64
