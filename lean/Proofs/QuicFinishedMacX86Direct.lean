import Proofs.QuicHkdfExtractX86Area

import Proofs.QuicHkdfExtractX86Child

namespace Quic.FinishedMac.X86_64.Direct
open Quic.HkdfExtract Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : Val} {s : Cpu}

structure DirectArgs (low dst : Val) (s : Cpu) : Prop where
  sp : s.regs.get .rsp = atByte low 840
  salt : s.regs.get .rdi = atByte low 880
  ikm : s.regs.get .rsi = atByte low 936
  scratch : s.regs.get .rdx = atByte low 992
  output : s.regs.get .rcx = dst

theorem DirectArgs.workspace (h : DirectArgs low dst s) : entryWorkspace s = slice low 16 824 := by
  rw [entryWorkspace,h.sp,slice,atByte,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

theorem DirectArgs.key (h : DirectArgs low dst s) : entryInputKey s 56 = slice low 880 56 := by
  rw [entryInputKey,h.salt];rfl

theorem DirectArgs.msg (h : DirectArgs low dst s) : entryMessage s 56 = slice low 936 56 := by
  rw [entryMessage,h.ikm];rfl

theorem DirectArgs.buf (h : DirectArgs low dst s) : entryScratch s 160 = slice low 992 160 := by
  rw [entryScratch,h.scratch];rfl

theorem DirectArgs.ret (h : DirectArgs low dst s) : entryReturn s = slice low 840 8 := by
  rw [entryReturn,h.sp];rfl

theorem DirectArgs.mac (h : DirectArgs low dst s) : entryMac s = ⟨dst,32⟩ := by
  rw [entryMac,h.output]

theorem directFetch (a : Area base low dst) (h : DirectArgs low dst s) (loaded : Images base s.mem) :
    EntryFetchAuthority base s 160 (grants base low dst).authority := by
  refine ⟨a.code entry (by simp [localBodies]), ?_, a.code key (by simp [localBodies]), ?_,
    a.code finish (by simp [localBodies]), ?_, loaded.bodies finish (by simp [localBodies]), ?_, ?_⟩
  · exact fun i hi => a.blocked _ (a.body entry (by simp [localBodies]) i hi)
  · exact fun i hi => a.blocked _ (a.body key (by simp [localBodies]) i hi)
  · exact fun i hi => a.blocked _ (a.body finish (by simp [localBodies]) i hi)
  · rw [h.buf]
    exact fun _ member => Or.inr (Or.inl member)
  · rw [h.sp];exact a.slot 840 (by decide)

theorem directResources (a : Area base low dst) (args : DirectArgs low dst s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    EntryResources base s 56 56 160 (grants base low dst).authority := by
  constructor
  all_goals try simp only [args.workspace,args.key,args.msg,args.buf,args.ret,args.mac,args.sp,
    args.salt,args.ikm,args.scratch]
  · rw [a.stack.index (by decide)]
    omega
  · exact a.stack.mod16 (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.outputEnd
  · exact a.stack.valid (by decide) (by decide)
  · exact a.shaEnd
  · exact a.codeEnd key (by simp [localBodies])
  · exact a.codeEnd entry (by simp [localBodies])
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=16) (j:=824) (k:=1232) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.readOnly p (.inl h.2)).1 (a.stack.sub (i:=16) (j:=824) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inr ⟨key,by simp [localBodies],h.2⟩)).1 (a.stack.sub (i:=16) (j:=824) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inr ⟨entry,by simp [localBodies],h.2⟩)).1 (a.stack.sub (i:=16) (j:=824) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => a.separate p (a.stack.sub (i:=840) (j:=8) (k:=1232) (by decide) (by decide) _ h.1) h.2
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.readOnly p (.inr ⟨entry,by simp [localBodies],h.2⟩)).1 (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inl h.2)).1 (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inl h.2)).2 h.1
  · exact fun p h => a.stackValid p (a.stack.sub (i:=880) (j:=56) (k:=1232) (by decide) (by decide) _ h)
  · exact fun p h => a.stackValid p (a.stack.sub (i:=936) (j:=56) (k:=1232) (by decide) (by decide) _ h)
  · exact fun p h => a.stackValid p (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h)
  · exact a.outputValid
  · exact fun p h => a.stackValid p (a.stack.sub (i:=16) (j:=824) (k:=1232) (by decide) (by decide) _ h)
  · exact fun p h => a.textValid p (.inl h)
  · exact fun p h => a.textValid p (.inr ⟨key,by simp [localBodies],h⟩)
  · exact fun p h => a.textValid p (.inr ⟨entry,by simp [localBodies],h⟩)
  · rw [← args.sp];exact link
  · simpa using (a.code finish (by simp [localBodies]) 0 (by decide)).1
  · exact ⟨(a.code finish (by simp [localBodies]) 33 (by decide)).1,
      (a.code finish (by simp [localBodies]) 175 (by decide)).1⟩
  · exact fun p h => Or.inl (a.stack.sub (i:=880) (j:=56) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inl (a.stack.sub (i:=936) (j:=56) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inl (a.stack.sub (i:=992) (j:=160) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inr (Or.inr h)
  · exact fun p h => Or.inl (a.stack.sub (i:=16) (j:=824) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inl (a.stack.sub (i:=16) (j:=824) (k:=840) (by decide) (by decide) _ h)
  · exact fun p h => Or.inr h
  · intro i hi
    exact Or.inl (caller_region_contains_offset (imageRegion (shaAddress base)) a.shaEnd i
      (Nat.lt_of_lt_of_le hi (by decide +kernel : codeEnd ≤ image.size)))

variable {salt ikm : Argument}

structure DirectCall (base low dst : Val) (s : Cpu) (salt ikm : Argument) : Prop where
  area : Area base low dst
  code : Images base s.mem
  live : s.ms = none
  forward : s.flags.df = false
  pc : s.rip = routineAddress base entry
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  sp : s.regs.get .rsp = atByte low 840
  key : s.regs.get .rdi = atByte low 880
  message : s.regs.get .rsi = atByte low 936
  scratch : s.regs.get .rdx = atByte low 992
  output : s.regs.get .rcx = dst
  first : valid salt
  second : valid ikm
  saltAt : EncodedByteList (byteView s.mem) (atByte low 880) (block salt)
  ikmAt : EncodedByteList (byteView s.mem) (atByte low 936) (block ikm)
  size : s.mem.readSize .q (atByte low 992) = 160

namespace DirectCall

variable (p : DirectCall base low dst s salt ikm)
include p

theorem args : DirectArgs low dst s := ⟨p.sp,p.key,p.message,p.scratch,p.output⟩

theorem hmac : EntryCall base s (block salt) (block ikm) 56 56 160
    (grants base low dst).authority := by
  have h := p.args
  have code := p.code
  refine ⟨layout p.first, layout p.second, Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, ?_, ?_, ?_, directResources p.area h p.link, code.bodies entry (by simp [localBodies]),
    code.bodies Crypto.HMACSHA256.X86_64.key (by simp [localBodies]),code.sha,directFetch p.area h code⟩
  · change 56 < 2^64; decide
  · rw [count p.first];decide
  · rw [count p.second];decide
  · rw [h.salt]
    exact p.saltAt
  · rw [h.ikm]
    exact p.ikmAt
  · rw [h.scratch]; exact p.size
  · exact p.pc
  · exact p.live
  · exact p.forward

end DirectCall

structure Effect (base low dst : Val) (s t : Cpu) (salt ikm : Argument) : Prop where
  live : t.ms = none
  platform : platformState t = platformState s
  preserved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = atByte low 848
  status : t.regs.get .rax = 0
  result : ∀ i : Fin 32, (reference salt ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read (atByte dst i.val)))
  frame : ∀ p, ¬ (grants base low dst).write p → t.mem.read p = s.mem.read p

def log (base : Val) (s : Cpu) (salt ikm : Argument) :=
  entryNativeEvents base s (block salt) (block ikm) 160

theorem child (p : DirectCall base low dst s salt ikm) :
    ∃ t, Run base (grants base low dst) s (log base s salt ikm) t ∧
      (log base s salt ikm).length ≤ 21023 ∧ Effect base low dst s t salt ikm := by
  have caller := p.hmac
  obtain ⟨t,⟨exec⟩⟩ := entry_execution_from_caller base s (block salt) (block ikm) 56 56 160
    (grants base low dst).authority caller.keyLayout caller.messageLayout caller.keyFits
    caller.messageFits caller.keySize caller.keyLength caller.messageLength caller.encodedKey
    caller.encodedMessage caller.size caller.minCap caller.cap64 caller.pc caller.live
    caller.direction caller.resources caller.entryLoaded caller.keyLoaded caller.shaLoaded
  have run := exec.native caller.fetchAuthority
  have result := exec.result
  have bound := entry_native_step_bound base s (block salt) (block ikm) 160
  rw [count p.first,count p.second] at bound
  refine ⟨t,path run,bound, result.live,run.platform,result.registers,result.link,?_,?_,?_,?_⟩
  · rw [result.stack,p.sp,atByte,atByte,BitVec.add_assoc]
    rfl
  · rw [result.status]
    change BitVec.ofNat 64 (Crypto.Reference.hkdfExtract _ _ 160).status = _
    rw [success salt p.second]
    rfl
  · intro i
    have value := result.digest (room p.second)
    rw [p.output] at value
    have atI := congrArg (fun v => v[i.val]'i.isLt) value
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map,
      byteView_read] at atI
    rw [byte_at,atByte,atI]
    rfl
  · intro a off
    apply result.frame a
    · rw [p.args.workspace]
      exact fun h => off (.inl (p.area.stack.sub (by decide) (by decide) a h))
    · rw [p.scratch,count p.second]
      have eq : atByte low 992 + 8#64 = atByte low 1000 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 1000 120).Contains a at hit
      apply off
      refine Or.inr (Or.inl ?_)
      change (slice low 992 160).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      omega
    · rw [entryMac,p.output]
      exact fun h => off (.inr (.inr h))

theorem public_log {t : Cpu} {salt' ikm' : Argument}
    (p : DirectCall base low dst s salt ikm) (r : DirectCall base low dst t salt' ikm') :
    log base s salt ikm = log base t salt' ikm' :=
  entry_native_events_equal ⟨p.sp.trans r.sp.symm,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,(count p.first).trans (count r.first).symm,rfl,(count p.second).trans (count r.second).symm⟩

#print axioms child
#print axioms public_log

end Quic.FinishedMac.X86_64.Direct
