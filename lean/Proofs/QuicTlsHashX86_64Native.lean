import Expected.QuicTlsHashX86_64Native
import Proofs.AsmCrypto.X86_64.NativeSafety
import Proofs.QuicTlsHashReference
import Proofs.QuicTlsHashX86_64Trace

namespace Quic.TlsHash.X86_64.Native
open X86 Crypto.X86_64
open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)

attribute [local irreducible] Crypto.X86_64.fetch X86.step dataAccesses callEvents Crypto.X86_64.image

/-- The SHA return word is read-only. Establish its bytewise preservation
from the actual stores and keep the private frame at 504 bytes. -/
theorem unchanged {base : Val} {s t : Cpu} {events : List Event} {r w : Val → Prop}
    (run : ObservedExecution base s events t) (safe : DataWithin r w events)
    (p : Val) (notWritten : ¬ w p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @cons s next out i accesses tail fetched executed observed rest ih =>
    rw [ih (fun e h => safe e (List.mem_cons_of_mem _ h))]
    have live : s.stopped = false := by
      cases stopped : s.stopped
      · rfl
      · simp [stepLoaded, stopped, guard, failure] at executed
    have one : X86.step i s = next := by simpa [stepLoaded, live, fetched, guard, failure] using executed
    obtain ⟨patch,writes,after,_⟩ := scalar_memory_effect i s s.mem accesses
      (fetched_scalar fetched) observed (fun _ _ => rfl)
    rw [← one, after]
    apply patch.frame
    intro hit
    obtain ⟨a,ha,writing,contains⟩ := writes p hit
    apply notWritten
    have grant := safe _ List.mem_cons_self a ha p contains
    simpa only [writing,if_true] using grant

def bytes (s : Cpu) := memoryBytes s.mem (s.regs.rdi + 24) (s.mem.readSize .q (s.regs.rdi + 16)).toNat
def message (s : Cpu) : ByteList := ⟨7464,24,(bytes s).toByteArray⟩

theorem count (s : Cpu) : (message s).bytes.size = (s.mem.readSize .q (s.regs.rdi + 16)).toNat := by
  simp [message,bytes,memoryBytes]

theorem payload (s : Cpu) (i : Fin (message s).bytes.size) :
    s.mem.read (s.regs.get .rdi+BitVec.ofNat 64 ((message s).offset+i.val)) =
    ((message s).bytes.get! i.val).toBitVec := by
  change s.mem.read (s.regs.rdi+BitVec.ofNat 64 (24+i.val)) = ((bytes s).toByteArray.get! i.val).toBitVec
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  have small := Nat.lt_of_lt_of_eq i.isLt (count s)
  have inRange : i.val < (List.range (s.mem.readSize .q (s.regs.rdi + 16#64)).toNat).length := by simpa using small
  simp [ByteArray.get!,bytes,memoryBytes]
  rw [List.getElem?_eq_getElem inRange]
  simp

theorem digest_read {s t : Cpu} (bound : (message s).bytes.size < 2^61) (result : CallResult s t (message s)) :
    memoryBytes t.mem s.regs.rsi 32 = (digest s.mem s.regs.rdi).toList := by
  have eq := result.digest
  simp only [Crypto.Reference.sha256,Crypto.Reference.digest,if_neg (Nat.not_le.mpr bound),
    Bridge.digest_eq] at eq
  change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (message s).bytes).toList
  apply List.ext_getElem
  · simp [memoryBytes]
  · intro i hi hj
    have small : i < 32 := by simpa [memoryBytes] using hi
    have read := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) eq
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at read
    simp [memoryBytes]
    exact congrArg UInt8.ofBitVec read

theorem frame_start {s : Cpu} (lo : 504 ≤ s.regs.rsp.toNat) :
    (frameBase s).toNat = s.regs.rsp.toNat - 504 := by
  change (s.regs.rsp - 504#64).toNat = _
  rw [BitVec.toNat_sub_of_le (show (504#64).toNat ≤ s.regs.rsp.toNat from lo)]
  rfl

theorem post {base s t} (entry : CallerEntry base s (message s) 7464)
    (lo : 504 ≤ s.regs.rsp.toNat)
    (result : CallResult s t (message s))
    (run : ObservedExecution base s (callEvents base s (message s)) t) : ShaReturn s t := by
  refine ⟨result.pc, result.stack, result.live, result.status, ?_, digest_read entry.bound result, ?_⟩
  · exact Prod.ext (result.saved 0) (Prod.ext (result.saved 1) (Prod.ext (result.saved 2)
      (Prod.ext (result.saved 3) (Prod.ext (result.saved 4) (result.saved 5)))))
  · intro p dst stack
    apply unchanged run (sha256_data_within entry) p
    change ¬ ((Region.mk s.regs.rsi 32).Contains p ∨ (Region.mk (frameBase s) 504).Contains p)
    simp only [Region.Contains,frame_start lo]
    unfold outside at *
    omega

theorem setup {link base s} (e : Entry link base s) :
    CallerEntry (target link base) (entered link s) (message (entered link s)) 7464 := by
  let t := entered link s
  have cond := e.toEntryConditions
  have ⟨layout,live,lo,align,left,right⟩ := entered_layout cond
  have ⟨aligned,_,size,off,len,vp,vq,apart⟩ := layout
  have sp : t.regs.rsp.toNat = s.regs.rsp.toNat - 96 := spill_nat cond (n := 12) (by decide)
  have start : (frameBase t).toNat = s.regs.rsp.toNat - 600 := by rw [frame_start lo,sp]; omega
  have lower := e.stackLower
  have upper := e.stackUpper
  have len' : (message t).bytes.size ≤ 7440 := Nat.le_trans (Nat.le_of_eq (count t)) len
  have pc : t.rip = target link base := congrArg (target link) e.pc
  refine ⟨live,pc,?_,⟨Nat.le_refl 24,(by decide : 24 % 8 = 0),(by decide : 24 ≤ 7464),len'⟩,?_,?_,?_,
    align, aligned, vp, vq, ?_, e.shaEnd, ?_, ?_, ?_, ?_, ?_, e.shaCanonical, ?_,
    size,off,(count t).symm,payload t⟩
  · intro i hi
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset
      (imageRegion (target link base)) e.shaEnd i hi
    have away := (e.shaSeparate (target link base + BitVec.ofNat 64 i) inside).1
    change (callMemory s).read _ = _
    rw [call_memory_outside cond (by unfold outside at *; omega)]
    exact e.shaLoaded i hi
  · exact (by decide : 7464 < 2^64)
  · exact Nat.le_refl _
  · exact Nat.lt_of_le_of_lt len' (by decide)
  · change (frameBase t).toNat + 512 ≤ 2^64
    rw [start]; omega
  · intro p both
    change inside p t.regs.rdi 7464 ∧ inside p (frameBase t) 512 at both
    change t.regs.rsp.toNat + 8 ≤ t.regs.rdi.toNat ∨
      t.regs.rdi.toNat + 7464 ≤ t.regs.rsp.toNat - 504 at left
    unfold inside at both
    omega
  · intro p both
    have away := (e.shaSeparate p both.1).1
    have here : inside p (frameBase t) 512 := both.2
    unfold outside at away
    unfold inside at here
    omega
  · intro p both
    change inside p (frameBase t) 512 ∧ inside p t.regs.rsi 32 at both
    change t.regs.rsp.toNat + 8 ≤ t.regs.rsi.toNat ∨
      t.regs.rsi.toNat + 32 ≤ t.regs.rsp.toNat - 504 at right
    unfold inside at both
    omega
  · intro p both
    have away := (e.shaSeparate p both.1).2
    have here : inside p (s.regs.rdi + 616) 32 := both.2
    unfold outside at away
    unfold inside at here
    omega
  · intro p both
    change inside p t.regs.rdi 7464 ∧ inside p t.regs.rsi 32 at both
    change t.regs.rsi.toNat + 32 ≤ t.regs.rdi.toNat ∨ t.regs.rdi.toNat + 7464 ≤ t.regs.rsi.toNat at apart
    unfold inside at both
    omega
  · change canonical (continuation (entered link s)) = true
    rw [callee_return_slot,e.pc];exact e.resume

variable {link : LinkProfile} {base : Val} {s : Cpu}

theorem enteredCount (e : Entry link base s) :
    (message (entered link s)).bytes.size = countAt s := by
  rw [count]
  exact congrArg BitVec.toNat (header_read e.toEntryConditions 16 (by decide))

def events (link : LinkProfile) (base : Val) (s : Cpu) :=
  callEvents (target link base) (entered link s) (message (entered link s))

theorem sameEvents {a b : Cpu} (ea : Entry link base a) (eb : Entry link base b) (p : Public a b) :
    events link base a = events link base b := by
  refine same_call_events ⟨?_,?_,?_,?_,rfl,?_⟩
  · exact congrArg (· + 704) p.1.2.2.1
  · exact congrArg (· + 616) p.1.2.2.1
  · exact congrArg (· - 96) p.1.2.1
  · change continuation (entered link a) = continuation (entered link b)
    rw [callee_return_slot,callee_return_slot,p.1.1]
  · rw [enteredCount ea,enteredCount eb,p.2]

theorem middle (e : Entry link base s) :
    ∃ t, ShaReturn (entered link s) t ∧
      ObservedExecution (target link base) (entered link s) (events link base s) t ∧
      returnAt (target link base) (events link base s).length (entered link s) = some t ∧
      (events link base s).length = steps (countAt s) := by
  obtain ⟨t,ret,result,run⟩ := sha256_observed _ _ _ _ (setup e)
  refine ⟨t,post (setup e) (entered_layout e.toEntryConditions).2.2.1 result run,run,?_,?_⟩
  · unfold events
    rw [callEvents_length]
    exact ret
  · unfold events
    rw [callEvents_length,enteredCount e]
    unfold callSteps bodySteps optionalMove steps
    split <;> omega

theorem complete (e : Entry link base s) {pre last : List Observation} {t out : Cpu}
    (before : ObservedReplay link base s pre (entered link s)) (n : pre.length = 10)
    (h : ShaReturn (entered link s) t)
    (exec : ObservedExecution (target link base) (entered link s) (events link base s) t)
    (ret : returnAt (target link base) (events link base s).length (entered link s) = some t)
    (k : (events link base s).length = steps (countAt s))
    (after : ObservedReplay link base t last out) (m : last.length = 8) :
    Run link base s out pre (events link base s) last := by
  have cond := e.toEntryConditions
  refine ⟨_,_,before,n,exec,ret,k,after,m,caller_stack_accesses cond before n h after m,?_,?_⟩
  · intro ev he access ha i hi
    have safe := sha256_data_within (setup e) ev he access ha _ ⟨i,hi,rfl⟩
    have frame : frameBase (entered link s) = s.regs.rsp - 600 := by
      change s.regs.rsp - 96#64 - 504#64 = _
      rw [BitVec.sub_sub];rfl
    split at safe <;> rename_i dir
    · simp only [dir,if_true]
      rw [← frame]
      exact safe
    · simp only [if_neg dir]
      rw [← frame]
      exact safe.imp_left And.left
  · obtain ⟨_,mid,res,_,related,replayed,rest⟩ := outcome_from_post
      (fun _ b => b = t) cond ⟨t,rfl,h⟩
    subst mid
    have same := Replay.deterministic (show Replay link base t 8 out by
      simpa only [m] using after.replay) replayed
    rw [same]; exact rest

theorem equal (link : LinkProfile) (base : Val) : EqualAt link base := by
  intro a b ea eb publicData
  obtain ⟨t,h,exec,ret,k⟩ := middle ea
  obtain ⟨u,h',exec',ret',k'⟩ := middle eb
  obtain ⟨pre,last,x,y,before,before',n,after,after',m⟩ := caller_trace link base a b
    ea.toEntryConditions eb.toEntryConditions publicData.1 _ _
    (replay_to_callee ea.toEntryConditions) (replay_to_callee eb.toEntryConditions) _ _ h h'
  refine ⟨pre,events link base a,last,x,y,complete ea before n h exec ret k after m,?_⟩
  rw [sameEvents ea eb publicData]
  exact complete eb before' n h' exec' ret' k' after' m

#print axioms equal

end Quic.TlsHash.X86_64.Native
