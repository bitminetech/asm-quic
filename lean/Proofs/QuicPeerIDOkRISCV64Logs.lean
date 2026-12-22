import Expected.QuicPeerIDOkRISCV64Outcome
import Proofs.QuicPeerIDOkRISCV64Hashed
import Proofs.QuicPeerIDOkRISCV64CheckRun


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def beforeLog (p : Placement) (base : Address) (s : RAMMachine) :=
  if size p s ≤ 42 then copyLog p base s ++ [quiet base 126,quiet base 130]
  else copyLog p base s ++ (tagLog base s ++ enterLog base)

def afterLog (p : Placement) (base : Address) (s : RAMMachine) :=
  if size p s ≤ 42 then checkLog p base s else [quiet base 238] ++ checkLog p base s

theorem beforeBound (e : Entry p base s perm) : (beforeLog p base s).length ≤ 256 := by
  have := e.hostBound
  unfold beforeLog copyLog
  split <;> simp only [List.length_append,pre,shortLog,longLog,tagLog,enterLog,setupLog,callLog,invokeLog,
    coreLog,testLog,resumeLog,List.length_map,List.length_range,List.length_cons,List.length_nil,
    byteLength,wordLength] <;> omega

theorem afterBound (p : Placement) (base : Address) (s : RAMMachine) :
    (afterLog p base s).length ≤ 512 := by
  have := extentBound p s
  have bound : (checkLog p base s).length ≤ 511 := by
    unfold checkLog compareLog
    split <;> simp only [List.length_append,pointersLog,stageLog,sendLog,lengthsLog,tailLog,
      beginLog,equalLog,scanLength,equalRetLog,compareRetLog,exitLog,restoreLog,
      List.length_map,List.length_range,List.length_cons,List.length_nil] <;> omega
  unfold afterLog
  split
  · omega
  · rw [List.length_append,List.length_singleton];omega

theorem beforePublic (pub : Public p s t) : beforeLog p base s = beforeLog p base t := by
  have sp : stack s = stack t := congrArg (fun a => a-368) pub.1
  have bytes (r off k j : Nat) : byteLog base r s off k j = byteLog base r t off k j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => simp only [byteLog,byteMoveLog,ih,cursor,host,pub.2.1,sp]
  have words (off k j : Nat) : wordLog base s off k j = wordLog base t off k j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => simp only [wordLog,wordMoveLog,ih,cursor,host,pub.2.1,sp]
  simp only [beforeLog,copyLog,tagLog,pre,shortLog,longLog,setupLog,callLog,invokeLog,coreLog,
    resumeLog,slot,cursor,bytes,words,sp,pub.2.1,pub.2.2.2.1]

theorem afterPublic (pub : Public p s t) : afterLog p base s = afterLog p base t := by
  have sp : stack s = stack t := congrArg (fun a => a-368) pub.1
  have pairs (k j : Nat) : scanLog base s k j = scanLog base t k j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => simp only [scanLog,pairLog,ih,idPtr,cursor,expected,pub.2.1,sp]
  simp only [afterLog,checkLog,pointersLog,stageLog,compareLog,lengthsLog,beginLog,equalLog,
    exitLog,slot,cursor,extent,pairs,sp,pub.2.1,pub.2.2.2.1,pub.2.2.2.2]

end Quic.PeerIDOk.RISCV64
