import Proofs.QuicTlsHashARM64Registered
import Expected.QuicPeerIDOkARM64Hash
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Crypto.ARM64.Imported
open Crypto.Reference (ByteList)
open Quic.TlsHash.ARM64.Native (inside budget Fetched fetchedPath)


def message (s : State) : ByteList :=
  ⟨152,24,bytes s.mem (s.readReg64 .x0 + 24) (s.mem.read64 (s.readReg64 .x0 + 16)).toNat⟩

theorem count (s : State) : (message s).bytes.size = (s.mem.read64 (s.readReg64 .x0 + 16)).toNat := by
  simp [message,bytes]


theorem payload (s : State) (i : Fin (message s).bytes.size) :
    s.mem.read8 (s.readReg64 .x0+BitVec.ofNat 64 ((message s).offset+i.val)) =
      ((message s).bytes.get! i.val).toBitVec := Native.payload s i

theorem digest_read {u v : State} {b : Address} (e : CallerEntry b u (message u) 152)
    (result : memoryBytes32 v.mem (u.readReg64 .x1) = (Crypto.Reference.digest (message u).bytes).map UInt8.toBitVec)
    (i : Nat) (hi : i < 32) :
    UInt8.ofNat (v.mem.read8 (u.readReg64 .x1 + BitVec.ofNat 64 i)).toNat =
      (digest u.mem (u.readReg64 .x0 + 24) (u.mem.read64 (u.readReg64 .x0 + 16)).toNat).toList[i]! := by
  simp only [Crypto.Reference.digest,if_neg (Nat.not_le.mpr e.length),Quic.TlsHash.Bridge.digest_eq] at result
  have h := congrArg (fun a : Vector (BitVec 8) 32 => a[i]) result
  simp only [memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at h
  change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (message u).bytes).toList[i]!
  rw [getElem!_pos _ _ (by simpa),h]
  simp

theorem middle {u : State} {b : Address} (e : CallerEntry b u (message u) 152) :
    ∃ v obs, ShaReturn u v ∧ Fetched b u obs v ∧
    runToReturn (Crypto.ARM64.Imported.program b) (budget (message u).bytes.size) u = some v ∧
    obs.length ≤ budget (message u).bytes.size ∧
    runWordsObserved (wholeCallCode (BitVec.ofNat 64 (message u).bytes.size)) u = some (v,obs) := by
  have inputs := caller_entry_inputs _ _ _ _ e
  obtain ⟨v,executed,path,state,nv,sp,pc,zero,running,out⟩ :=
    whole_call_sha256_staticPath _ _ _ inputs
  obtain ⟨obs,observed⟩ := runWords_observed _ _ _ executed
  obtain ⟨fetched,perm⟩ := fetchedPath b _ u v obs (whole_call_permitted _) e.loaded observed path running
  have fits : (message u).bytes.size < 2^64 := by have := e.length;omega
  have ret := whole_call_return_from_path b u v _ e.loaded executed path running
  have bound := whole_call_code_bound (BitVec.ofNat 64 (message u).bytes.size)
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at bound ret
  have frame (p : Address) (dst : p.toNat < (u.readReg64 .x1).toNat ∨
      (u.readReg64 .x1).toNat + 32 ≤ p.toNat)
      (stk : p.toNat < u.sp.toNat - 416 ∨ u.sp.toNat ≤ p.toNat) :
      v.mem.cells p = u.mem.cells p := by
    apply whole_call_memory_frame _ _ _ inputs _ executed
    · apply caller_outside_delta (callerStack u) e.stackValid
      have lo := e.stackAvailable
      change ¬inside p (u.sp - 416#64) 416
      unfold inside
      rw [BitVec.toNat_sub_of_le (show (416#64).toNat ≤ u.sp.toNat from lo),show (416#64).toNat = 416 from rfl]
      omega
    · apply caller_outside_delta (callerOutput u) e.outputValid
      change ¬inside p (u.readReg64 .x1) 32
      unfold inside;omega
  refine ⟨v,obs,⟨pc,sp,running,zero,digest_read e out,?_,
    fun p hd hs => read8_of_cell p (frame p hd hs),frame,perm,(congrArg State.trace state : (returnStable v).trace = _),(congrArg State.symtab state : (returnStable v).symtab = _)⟩,
    fetched,ret,?_,observed⟩
  · intro r
    have k := congrFun nv ⟨r.val+1,by omega⟩
    simp only [nonvolatile] at k
    rw [show 19 + r.val = 18 + (r.val + 1) by omega];exact k
  · rw [serial_observed_length _ _ _ _ observed]
    exact bound


theorem confined {b : Address} {u v : State} {body : List InstructionObservation}
    (e : CallerEntry b u (message u) 152)
    (trace : runWordsObserved (wholeCallCode (BitVec.ofNat 64 (message u).bytes.size)) u = some (v,body)) :
    Confined b u body := by
  let auth : Crypto.Baseline.Authority :=
    ⟨fun p => (callerInput u 152).Contains p ∨ permissionReadFootprint b u (message u) p,
      permissionWriteFootprint u,(callerImage b).Contains⟩
  have loaded := codeLoaded_iff.mp e.loaded
  have grants : PermissionViewInputs b u (message u) 152 auth :=
    ⟨e.layout,e.size64,e.accessible,e.headerFits,e.length,e.messageAligned,e.digestAligned,
      e.stackAligned,e.stackAvailable,e.inputValid,e.outputValid,e.stackValid,e.imageValid,
      e.outputInput,e.outputStack,e.outputImage,e.stackInput,e.stackImage,
      fun _ h => .inl h,fun _ h => .inr (.inl h),fun _ h => .inr (.inr (.inl h)),
      fun _ h => .inr (.inr (.inr (.inr h))),fun _ h => .inr h,fun _ h => .inl h,
      fun _ h => .inr (.inr (.inr (.inl h))),fun _ h => h,
      e.sizeValue,e.offsetValue,e.countValue,e.bytes,e.pc,e.running,loaded.1,fun i hi => (loaded.2.2 i hi).1⟩
  obtain ⟨w,obs,result⟩ := sha256_logical_safe _ _ _ _ _ grants
  have pub : SamePublicCall u (logicalState b u (message u)) :=
    ⟨rfl,rfl,rfl,rfl,(logicalMemory_read64 b u (message u) _).symm⟩
  have same := sha256_observations_equal _ _ _ _ _ (caller_entry_inputs _ _ _ _ e)
    (permission_view_inputs _ _ _ _ _ grants) pub rfl _ _ _ _ trace result.observed
  rw [same.1]
  intro o ho
  have h := observed_call_access _ _ _ _ _ grants _ _ result o ho
  refine ⟨result.fetches o ho,?_,result.stackBound o ho⟩
  intro a ha i hi
  cases dir : a.write with
  | false => exact h.1 _ (.inr ⟨a,ha,dir,i,hi,rfl⟩)
  | true => exact h.2.1 _ ⟨a,ha,dir,i,hi,rfl⟩


theorem hashEqual {n : Nat} {a b : State} {pc : Address} (left : CallerEntry pc a (message a) 152)
    (right : CallerEntry pc b (message b) 152) (pub : SamePublicCall a b)
    (na : (message a).bytes.size = n) (nb : (message b).bytes.size = n) :
    ∃ t u obs, HashRun n pc a obs t ∧ HashRun n pc b obs u := by
  obtain ⟨t,x,h,exec,ret,k,tx⟩ := middle left
  obtain ⟨u,y,g,exec',ret',k',ty⟩ := middle right
  have same := sha256_observations_equal _ _ _ _ _ (caller_entry_inputs _ _ _ _ left)
    (caller_entry_inputs _ _ _ _ right) pub (na.trans nb.symm) _ _ _ _ tx ty
  rw [na] at ret k
  rw [nb] at ret' k'
  refine ⟨t,u,x,⟨confined left tx,exec,ret,k,h⟩,?_⟩
  rw [same.1]
  exact ⟨confined right ty,exec',ret',k',g⟩

#print axioms hashEqual
end Quic.PeerIDOk.ARM64
