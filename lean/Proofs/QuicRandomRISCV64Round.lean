import Proofs.QuicRandomRISCV64Return


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

variable {body : List Crypto.RISCV64.Access}

def roundLog (base : Address) (s : RAMMachine) (off n : Nat) (body : List Crypto.RISCV64.Access) : Round :=
  ⟨callLog base s,body,minLog base n ++ (selectLog base s ++
    (transferLog base s off (min 32 n) ++ tailLog base))⟩

theorem roundBound (base : Address) (s : RAMMachine) (off n : Nat) (body : List Crypto.RISCV64.Access) :
    (roundLog base s off n body).tail.length ≤ 260 := by
  simp only [roundLog,minLog,selectLog,transferLog,gateLog,tailLog]
  split <;> split <;>
    simp only [slowLog,fastLog,slowStart,fastStart,testLog,resumeLog,List.length_append,
      wordLength,byteLength,List.length_cons,List.length_nil] <;> omega

theorem roundPublic (pub : Public s t) : roundLog base s off n body = roundLog base t off n body := by
  have sp : stack s = stack t := congrArg (fun a => a-224) pub.1
  have bytes (r k j : Nat) : byteLog base r s off k j = byteLog base r t off k j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => simp only [byteLog,byteMoveLog,ih,cursor,digestPtr,pub.2.2.2.1,sp]
  have words (k j : Nat) : wordLog base s off k j = wordLog base t off k j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => simp only [wordLog,wordMoveLog,ih,cursor,digestPtr,pub.2.2.2.1,sp]
  simp only [roundLog,callLog,inputLog,selectLog,transferLog,slowLog,fastLog,slowStart,fastStart,
    resumeLog,slot,counter,key,mask,cursor,digestPtr,bytes,words,sp,pub.2.1,pub.2.2.2.1]

theorem emitted (h : Keep p s z t off len) (room : len ≤ 32) (base : Address) :
    (model p base s).segment t off len = (material p s z).take len := by
  rw [← h.digest]
  apply List.ext_getElem
  · simp [Loop.segment,collect,Nat.min_eq_left room]
  intro i hi hj
  have lt : i < len := by simpa [Loop.segment] using hi
  simp only [Loop.segment,collect,List.getElem_take,List.getElem_map,List.getElem_range]
  exact congrArg UInt8.ofBitVec (h.filled _ lt)

theorem nextRound (e : Entry p base s perm) (hd : Head p base s off n z)
    (prep : Path base z (callLog base s) t) (g : Entered p base s z t)
    (sha : HashRun p base s t body u) :
    ∃ v, (model p base s).One off n z (roundLog base s off n body) v := by
  have ext := hd.extent
  have small : size s < 2^64 := BitVec.isLt _
  obtain ⟨h,cur⟩ := resumed e hd g sha
  obtain ⟨a,q,f,num,cnt⟩ := minimum e h cur (by omega)
  obtain ⟨b,r,j⟩ := selectChunk e f num cnt (by omega) (by omega)
  obtain ⟨c,l,sent⟩ := transfer e j (by omega) (by omega)
  obtain ⟨v,last,head,keep⟩ := back e sent (by omega)
  exact ⟨v,⟨t,u,prep,rfl,sha,q.trans (r.trans (l.trans last)),roundBound _ _ _ _ _⟩,
    head,keep.count,fun i hi => congrArg UInt8.ofBitVec (keep.prefixKept i hi),emitted keep (by omega) _⟩

#print axioms nextRound
end Quic.Random.RISCV64
