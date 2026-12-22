import Proofs.QuicHkdfExtractARM64Area

import Proofs.QuicHkdfExtractARM64Child

namespace Quic.FinishedMac.ARM64.Direct
open Quic.HkdfExtract Quic.HkdfExtract.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : Arm64.State}

structure DirectArgs (low dst : BitVec 64) (s : Arm64.State) : Prop where
  sp : s.sp = atByte low 816
  salt : (s.readReg64 .x0) = atByte low 816
  ikm : (s.readReg64 .x1) = atByte low 872
  scratch : (s.readReg64 .x2) = atByte low 928
  output : (s.readReg64 .x3) = dst

theorem DirectArgs.workspace (h : DirectArgs low dst s) : entryWorkspace s = slice low 16 800 := by
  rw [entryWorkspace,stackRegion,h.sp,slice,atByte,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

theorem DirectArgs.key (h : DirectArgs low dst s) : entryKeyInput s 56 = slice low 816 56 := by
  rw [entryKeyInput,h.salt];rfl

theorem DirectArgs.msg (h : DirectArgs low dst s) : entryMessage s 56 = slice low 872 56 := by
  rw [entryMessage,h.ikm];rfl

theorem DirectArgs.buf (h : DirectArgs low dst s) : entryScratch s 160 = slice low 928 160 := by
  rw [entryScratch,h.scratch];rfl

theorem DirectArgs.mac (h : DirectArgs low dst s) : entryMac s = ⟨dst,32⟩ := by
  rw [entryMac,h.output]

theorem directResources (a : Area base low dst) (args : DirectArgs low dst s)
    (access : AccessOK low dst s.mem) : EntryResources base s 56 56 160 := by
  constructor
  all_goals try simp only [args.workspace,args.key,args.msg,args.buf,args.mac,args.sp,
    args.salt,args.ikm,args.scratch,args.output]
  · rw [a.stack.index (by decide)]
    omega
  · exact a.stack.mod16 (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.aligned
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.outputEnd
  · exact a.shaEnd
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=16) (j:=800) (k:=1200) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=16) (j:=800) (k:=1200) (by decide) (by decide) _ h.1)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=928) (j:=160) (k:=1200) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=928) (j:=160) (k:=1200) (by decide) (by decide) _ h.1)
  · exact fun p h => a.separate p (a.stack.sub (i:=816) (j:=56) (k:=1200) (by decide) (by decide) _ h.2) h.1
  · exact fun p h => a.separate p (a.stack.sub (i:=872) (j:=56) (k:=1200) (by decide) (by decide) _ h.2) h.1
  · exact fun p h => (a.shaFree p h.2).2 h.1
  · exact fun p h => access.read p (a.stack.sub (i:=816) (j:=56) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=872) (j:=56) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=928) (j:=160) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=928) (j:=160) (k:=1088) (by decide) (by decide) _ h)
  · exact access.output
  · exact fun p h => access.read p (a.stack.sub (i:=16) (j:=800) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=16) (j:=800) (k:=1088) (by decide) (by decide) _ h)

variable {salt ikm : Argument}

structure DirectCall (base low dst : BitVec 64) (s : Arm64.State) (salt ikm : Argument) : Prop where
  area : Area base low dst
  access : AccessOK low dst s.mem
  live : s.status = .Running
  bodies : EntryCode base s
  pc : s.pc = routineAddress base entry
  sp : s.sp = atByte low 816
  key : (s.readReg64 .x0) = atByte low 816
  message : (s.readReg64 .x1) = atByte low 872
  scratch : (s.readReg64 .x2) = atByte low 928
  output : (s.readReg64 .x3) = dst
  first : valid salt
  second : valid ikm
  saltAt : EncodedByteList s.mem (atByte low 816) (block salt)
  ikmAt : EncodedByteList s.mem (atByte low 872) (block ikm)
  size : s.mem.read64 (atByte low 928) = 160

namespace DirectCall

variable (p : DirectCall base low dst s salt ikm)
include p

theorem args : DirectArgs low dst s := ⟨p.sp,p.key,p.message,p.scratch,p.output⟩

theorem hmac : EntryCall base s (block salt) (block ikm) 56 56 160 := by
  have h := p.args
  have grants := directResources p.area h p.access
  refine ⟨layout p.first, layout p.second, Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, grants, p.bodies, p.pc, p.live⟩
  · change 56 < 2^64; decide
  · rw [count p.first];decide
  · rw [count p.second];decide
  · rw [h.salt]
    exact p.saltAt
  · rw [h.ikm]
    exact p.ikmAt
  · rw [h.scratch]; exact p.size

end DirectCall

structure ChildEffect (low dst : BitVec 64) (s t : Arm64.State) (salt ikm : Argument) : Prop where
  live : t.status = .Running
  preserved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = atByte low 816
  status : (t.readReg64 .x0) = 0
  result : ∀ i : Fin 32, (reference salt ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte dst i.val)))
  frame : ∀ p, ¬ within low 816 p → ¬ within (atByte low 928) 160 p → ¬ within dst 32 p →
    t.mem.cells p = s.mem.cells p

def Inner (base : BitVec 64) (s : Arm64.State) (salt ikm : Argument) (inner : List InstructionObservation) :=
  EntryTrace base s (block salt) (block ikm) 160 inner

theorem child (p : DirectCall base low dst s salt ikm) :
    ∃ t inner, Run base s inner t ∧
      NativeExecution base s inner t ∧
      Inner base s salt ikm inner ∧ inner.length ≤ 21741 ∧
      ChildEffect low dst s t salt ikm := by
  have caller := p.hmac
  obtain ⟨t,inner,exec,result,trace⟩ := entry_execution_from_caller base s (block salt) (block ikm) 56 56 160
    caller.keyLayout caller.messageLayout caller.keyAccessible caller.messageAccessible caller.keySize
    caller.keyLength caller.messageLength caller.keyValueAt caller.messageAt caller.capacityAt
    caller.capacityMinimum caller.capacityBound caller.resources caller.code caller.pc caller.live
  have run := exec.native_execution result.live
  have bound := entry_trace_step_bound trace
  rw [count p.first,count p.second] at bound
  refine ⟨t,inner,path run,run,trace,bound,result.live,result.saved,result.link,
    result.sp.trans p.sp,?_,?_,?_⟩
  · rw [result.status]
    change BitVec.ofNat 64 (Crypto.Reference.hkdfExtract _ _ 160).status = _
    rw [success salt p.second]
    rfl
  · intro i
    have value := result.mac (room p.second)
    rw [p.output] at value
    have atI := congrArg (fun v => v[i.val]'i.isLt) value
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at atI
    rw [byte_at,atByte,atI]
    rfl
  · intro a stk scratch dstAway
    apply result.frame a
    · rw [p.args.workspace]
      exact fun h => stk (p.area.stack.sub (by decide) (by decide) a h)
    · rw [p.scratch,count p.second]
      have eq : atByte low 928 + 8#64 = atByte low 936 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 936 120).Contains a at hit
      apply scratch
      change (slice low 928 160).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      omega
    · rw [entryMac,p.output]
      exact dstAway

theorem public_log {t : Arm64.State} {salt' ikm' : Argument} {xs ys : List InstructionObservation}
    (p : DirectCall base low dst s salt ikm) (r : DirectCall base low dst t salt' ikm')
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l : Inner base s salt ikm xs) (u : Inner base t salt' ikm' ys) :
    xs = ys :=
  EntryTrace.same_trace l u
    ⟨p.pc.trans r.pc.symm,p.sp.trans r.sp.symm,link,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,(count p.first).trans (count r.first).symm,rfl,(count p.second).trans (count r.second).symm⟩

#print axioms child
#print axioms public_log

end Quic.FinishedMac.ARM64.Direct
