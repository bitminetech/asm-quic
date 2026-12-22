import Expected.QuicTlsHashARM64Native
import Proofs.AsmCrypto.ARM64.NativeEqual
import Proofs.QuicTlsHashARM64Trace
import Proofs.QuicTlsHashReference

namespace Quic.TlsHash.ARM64.Native
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)

set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def message (s : State) : ByteList :=
  ⟨7464,24,bytes s.mem (s.readReg64 .x0 + 24) (s.mem.read64 (s.readReg64 .x0 + 16)).toNat⟩

theorem count (s : State) : (message s).bytes.size = (s.mem.read64 (s.readReg64 .x0 + 16)).toNat := by
  simp [message,bytes]

theorem rawPayload (m : Memory) (base : Addr) (n i : Nat) (hi : i < n) :
    m.read8 (base + BitVec.ofNat 64 i) = ((bytes m base n).get! i).toBitVec := by
  have inRange : i < (List.range n).length := by simpa
  simp [bytes,ByteArray.get!,List.getElem?_eq_getElem inRange]
  <;> simp

theorem payload (s : State) (i : Fin (message s).bytes.size) :
    s.mem.read8 (s.readReg64 .x0+BitVec.ofNat 64 ((message s).offset+i.val)) =
      ((message s).bytes.get! i.val).toBitVec := by
  have small := Nat.lt_of_lt_of_eq i.isLt (count s)
  rw [show (message s).offset = 24 from rfl,BitVec.ofNat_add,← BitVec.add_assoc]
  exact rawPayload _ _ _ _ small

variable {base delta : Addr} {s : State}

theorem shape (e : Entry base delta s) :
    let t := entry base delta s
    t.pc = target base delta ∧ t.readReg64 .lr = base + 40 ∧
    t.readReg64 .x0 = s.readReg64 .x0 + 704 ∧ t.readReg64 .x1 = s.readReg64 .x0 + 616 ∧
    t.mem = (savePrologue base s).mem ∧ t.sp = s.sp - 96 ∧ ShaEntry t := by
  have saved := save_prologue base s e.aligned e.frameAligned e.grants
  have pc : (savePrologue base s).pc = base + 28 := by rw [saved.2.2.2.2,e.pc]
  have r := relocated_target base delta _ pc
  have layout := prologue_tls_layout base s e.aligned e.frameAligned e.grants e.transcriptSeparate e.layout
  refine ⟨r.1,r.2.1,r.2.2.1.trans (congrArg (· + 704) saved.2.2.1),
    r.2.2.2.trans (congrArg (· + 616) saved.2.2.1),?_,?_,
    relocated_preconditions base delta _ (layout_satisfies _ layout)⟩
  · change (relocatedCall base delta (savePrologue base s)).mem = _
    rw [relocated_shape];rfl
  · change (relocatedCall base delta (savePrologue base s)).sp = _
    rw [relocated_shape];exact saved.1

theorem enteredCount (e : Entry base delta s) :
    (message (entry base delta s)).bytes.size = countAt s := by
  obtain ⟨_,_,src,_,mem,_⟩ := shape e
  rw [count,src,mem]
  exact congrArg BitVec.toNat (prologue_header base s e.aligned e.frameAligned e.grants e.transcriptSeparate 16 (by decide))

theorem setup (e : Entry base delta s) :
    CallerEntry (target base delta) (entry base delta s) (message (entry base delta s)) 7464 := by
  let t := entry base delta s
  have h : ShaEntry t := (shape e).2.2.2.2.2.2
  obtain ⟨pc,lr,src,dst,mem,sp,_⟩ := shape e
  rcases h with ⟨pa,qa,size,off,len,pv,qv,pq,_,_,_,live,lo,al,_,_,ps,qs⟩
  have stack : entryStack t = s.sp - 512 := by
    change (entry base delta s).sp - 416#64 = _
    rw [sp,BitVec.sub_sub];rfl
  have start : (entryStack t).toNat = t.sp.toNat - 416 := by
    unfold entryStack
    rw [BitVec.toNat_sub_of_le (show (416#64).toNat ≤ t.sp.toNat from lo)]
    rfl
  have len' : (message t).bytes.size ≤ 7440 := Nat.le_trans (Nat.le_of_eq (count t)) len
  have stackEnd : (entryStack t).toNat + 416 ≤ 2^64 := by rw [start]; omega
  refine ⟨⟨Nat.le_refl 24,(by decide : 24 % 8 = 0),(by decide : 24 ≤ 7464),len'⟩,
    (by decide : 7464 < 2^64), Nat.le_refl 7464,(by decide : 24 ≤ 7464),
    Nat.lt_of_le_of_lt len' (by decide),pa,qa,al,lo,pv,qv,stackEnd,e.shaExtent,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,payload t,pc,live,?_⟩
  · intro p h
    change inside p (t.readReg64 .x1) 32 ∧ inside p (t.readReg64 .x0) 7464 at h
    unfold inside at h; omega
  · intro p h
    change inside p (t.readReg64 .x1) 32 ∧ inside p (entryStack t) 416 at h
    unfold inside at h; omega
  · intro p h
    apply e.shaDigest p h.2
    rw [← dst]; exact h.1
  · intro p h
    change inside p (entryStack t) 416 ∧ inside p (t.readReg64 .x0) 7464 at h
    unfold inside at h; omega
  · intro p h
    apply e.shaStack p h.2
    rw [← stack]
    have part : inside p (entryStack t) 416 := h.1
    unfold inside at *; omega
  · intro p hp
    rw [mem]
    exact save_prologue_preserves_read base s e.aligned e.frameAligned e.grants p 1
      (e.inputRead p (by rw [← src];exact hp))
  · intro p hp
    rw [mem]
    exact save_prologue_preserves_read base s e.aligned e.frameAligned e.grants p 1
      (e.stackRead p (by rw [← stack];exact hp))
  · intro p hp
    rw [mem,save_prologue_preserves_write base s e.aligned e.frameAligned e.grants]
    apply e.stackWrite;rw [← stack];exact hp
  · intro p hp
    rw [mem,save_prologue_preserves_write base s e.aligned e.frameAligned e.grants]
    apply e.outputWrite;rw [← dst];exact hp
  · exact BitVec.toNat_inj.mp size
  · exact BitVec.toNat_inj.mp off
  · rw [count,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  · rw [mem]
    apply codeLoaded_of_cells e.shaLoaded
    intro i hi
    rw [program_code_length] at hi
    apply save_prologue_outside base s _ e.aligned e.frameAligned e.grants
    intro j hj eq
    have here := caller_region_contains_offset (callerImage (target base delta)) e.shaExtent i hi
    apply e.shaStack _ here
    change target base delta + BitVec.ofNat 64 i = _ at eq
    change inside (target base delta + BitVec.ofNat 64 i) _ _
    rw [eq]
    have low := e.stack
    change (s.sp - 512#64).toNat ≤ (s.sp - 96#64 + BitVec.ofNat 64 j).toNat ∧
      (s.sp - 96#64 + BitVec.ofNat 64 j).toNat < (s.sp - 512#64).toNat + 512
    have small : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have a : (s.sp - 96#64).toNat = s.sp.toNat - 96 := by
      rw [BitVec.toNat_sub_of_le (show (96#64).toNat ≤ s.sp.toNat from (show 96 ≤ s.sp.toNat by omega))];rfl
    have b : (s.sp - 512#64).toNat = s.sp.toNat - 512 := by
      rw [BitVec.toNat_sub_of_le (show (512#64).toNat ≤ s.sp.toNat from low)];rfl
    rw [BitVec.toNat_add,small,a,b,Nat.mod_eq_of_lt (by omega)]
    omega

theorem fetchedPath (b : Addr) (ws : List (BitVec 32)) (u v : State)
    (trace : List InstructionObservation)
    (permitted : PermittedWords ws) (loaded : (Crypto.ARM64.Imported.program b).CodeLoaded u.mem)
    (observed : runWordsObserved ws u = some (v,trace)) (path : StaticPath b ws u)
    (running : v.status = .Running) :
    Fetched b u trace v ∧ (∀ p, v.mem.perm p = u.mem.perm p) := by
  induction ws generalizing u trace with
  | nil =>
    simp only [runWordsObserved,Option.some.injEq,Prod.mk.injEq] at observed
    obtain ⟨rfl,rfl⟩ := observed
    exact ⟨.done _,fun _ => rfl⟩
  | cons word rest ih =>
    cases decoded : Arm64.decode word with
    | none => simp [StaticPath,decoded] at path
    | some i =>
      obtain ⟨tail,obs,rfl⟩ := labeled_observed_cons word rest u v trace i decoded observed
      have allowed := permitted word (by simp) i decoded
      have raw := fetch_observed_raw_execution _ _ _ _ obs
      have nextRunning := runWords_running_before rest _ v permitted.tail raw running
      have live := permitted_running_before i allowed u nextRunning
      have parts : (Crypto.ARM64.Imported.program b).fetch u.pc = some i ∧
          StaticPath b rest (Arm64.execInstWithSvc Arm64.noSyscalls i u) := by
        simpa only [StaticPath,decoded] using path
      obtain ⟨run,perm⟩ := ih _ tail permitted.tail (permitted_codeLoaded i allowed u loaded) obs parts.2
      refine ⟨.next live (loaded_fetch_of_fetch loaded parts.1) ?_,
        fun p => (perm p).trans (permitted_preserves_permissions i allowed u p)⟩
      rw [evalInst_permitted b i allowed u];exact run

theorem digest_read {u v : State} {b : Addr} (e : CallerEntry b u (message u) 7464)
    (result : memoryBytes32 v.mem (u.readReg64 .x1) = (Crypto.Reference.digest (message u).bytes).map UInt8.toBitVec)
    (i : Nat) (hi : i < 32) :
    UInt8.ofNat (v.mem.read8 (u.readReg64 .x1 + BitVec.ofNat 64 i)).toNat =
      (digest u.mem (u.readReg64 .x0 + 24) (u.mem.read64 (u.readReg64 .x0 + 16)).toNat).toList[i]! := by
  simp only [Crypto.Reference.digest,if_neg (Nat.not_le.mpr e.length),Bridge.digest_eq] at result
  have h := congrArg (fun a : Vector (BitVec 8) 32 => a[i]) result
  simp only [memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at h
  change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (message u).bytes).toList[i]!
  rw [getElem!_pos _ _ (by simpa),h]
  simp

theorem middle {u : State} {b : Addr} (e : CallerEntry b u (message u) 7464) :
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
  have frame (p : Addr) (dst : p.toNat < (u.readReg64 .x1).toNat ∨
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

theorem samePublic {a b : State} (ea : Entry base delta a) (eb : Entry base delta b) (p : Public a b) :
    SamePublicCall (entry base delta a) (entry base delta b) := by
  obtain ⟨_,la,ia,oa,_,sa,_⟩ := shape ea
  obtain ⟨_,lb,ib,ob,_,sb,_⟩ := shape eb
  constructor
  · rw [ia,ib,p.1.2.2.1]
  · rw [oa,ob,p.1.2.2.1]
  · rw [sa,sb,p.1.2.1]
  · exact la.trans lb.symm
  · simp only [(setup ea).offsetValue,(setup eb).offsetValue,message]

theorem confined {b : Addr} {u v : State} {body : List InstructionObservation}
    (e : CallerEntry b u (message u) 7464)
    (trace : runWordsObserved (wholeCallCode (BitVec.ofNat 64 (message u).bytes.size)) u = some (v,body)) :
    Confined b u body := by
  let auth : Crypto.Baseline.Authority :=
    ⟨fun p => (callerInput u 7464).Contains p ∨ permissionReadFootprint b u (message u) p,
      permissionWriteFootprint u,(callerImage b).Contains⟩
  have loaded := codeLoaded_iff.mp e.loaded
  have grants : PermissionViewInputs b u (message u) 7464 auth :=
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

theorem complete (e : Entry base delta s) {t : State}
    {pre last : List Observation} {body : List InstructionObservation}
    (h : ShaReturn (entry base delta s) t)
    (before : ObservedReplay (Quic.TlsHash.ARM64.program base) s pre (entry base delta s)) (n : pre.length = 10)
    (safe : Confined (target base delta) (entry base delta s) body)
    (exec : Fetched (target base delta) (entry base delta s) body t)
    (ret : runToReturn (Crypto.ARM64.Imported.program (target base delta))
      (budget (message (entry base delta s)).bytes.size) (entry base delta s) = some t)
    (k : body.length ≤ budget (message (entry base delta s)).bytes.size)
    (after : ObservedReplay (Quic.TlsHash.ARM64.program base) t last (restoreFull base t)) (m : last.length = 7) :
    Run base delta s pre body last := by
  rw [enteredCount e] at ret k
  exact ⟨t,before,n,safe,exec,ret,k,after,m,outcome_from_post _ _ _ _ e.toEntryConditions
    ⟨t,⟨rfl,rfl⟩,h⟩⟩

theorem equal (base delta : Addr) : EqualAt base delta := by
  intro a b ea eb publicData
  obtain ⟨t,left,h,exec,ret,k,trace⟩ := middle (setup ea)
  obtain ⟨u,right,h',exec',ret',k',trace'⟩ := middle (setup eb)
  have countEq : (message (entry base delta a)).bytes.size = (message (entry base delta b)).bytes.size := by
    rw [enteredCount ea,enteredCount eb,publicData.2]
  have same := sha256_observations_equal _ _ _ _ _ (caller_entry_inputs _ _ _ _ (setup ea))
    (caller_entry_inputs _ _ _ _ (setup eb)) (samePublic ea eb publicData) countEq _ _ _ _ trace trace'
  obtain ⟨pre,last,n,m,before,before',after,after'⟩ := caller_trace base delta a b
    ea.toEntryConditions eb.toEntryConditions publicData.1 t u h h'
  refine ⟨pre,left,last,complete ea h before n (confined (setup ea) trace) exec ret k after m,?_⟩
  rw [same.1]
  exact complete eb h' before' n (confined (setup eb) trace') exec' ret' k' after' m

#print axioms equal

end Quic.TlsHash.ARM64.Native
