import Proofs.QuicHkdfExtractRISCV64Area

import Proofs.QuicHkdfExtractRISCV64Child

namespace Quic.FinishedMac.RISCV64.Direct
open Quic.HkdfExtract Quic.HkdfExtract.RISCV64
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : CPU}

structure DirectArgs (low dst : BitVec 64) (s : CPU) : Prop where
  sp : (s.reg 2#5) = atByte low 912
  salt : (s.reg 10#5) = atByte low 1024
  ikm : (s.reg 11#5) = atByte low 1080
  scratch : (s.reg 12#5) = atByte low 1136
  output : (s.reg 13#5) = dst

theorem DirectArgs.workspace (h : DirectArgs low dst s) : entryWorkspace s = slice low 16 896 := by
  rw [entryWorkspace,stackRegion,h.sp,slice,atByte,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

theorem DirectArgs.key (h : DirectArgs low dst s) : entryKeyInput s 56 = slice low 1024 56 := by
  rw [entryKeyInput,h.salt];rfl

theorem DirectArgs.msg (h : DirectArgs low dst s) : entryMessageInput s 56 = slice low 1080 56 := by
  rw [entryMessageInput,h.ikm];rfl

theorem DirectArgs.buf (h : DirectArgs low dst s) : entryScratch s 160 = slice low 1136 160 := by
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
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=16) (j:=896) (k:=1312) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=16) (j:=896) (k:=1312) (by decide) (by decide) _ h.1)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=1136) (j:=160) (k:=1312) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => a.separate p (a.stack.sub (i:=1024) (j:=56) (k:=1312) (by decide) (by decide) _ h.2) h.1
  · exact fun p h => a.separate p (a.stack.sub (i:=1080) (j:=56) (k:=1312) (by decide) (by decide) _ h.2) h.1
  · exact fun p h => (a.shaFree p h.2).2 h.1
  · exact fun p h => access.read p (a.stack.sub (i:=1024) (j:=56) (k:=1296) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=1080) (j:=56) (k:=1296) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=1136) (j:=160) (k:=1296) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=1136) (j:=160) (k:=1296) (by decide) (by decide) _ h)
  · exact access.output
  · exact fun p h => access.read p (a.stack.sub (i:=16) (j:=896) (k:=1296) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=16) (j:=896) (k:=1296) (by decide) (by decide) _ h)

variable {salt ikm : Argument}

structure DirectCall (base low dst : BitVec 64) (s : CPU) (salt ikm : Argument) : Prop where
  area : Area base low dst
  access : AccessOK low dst s.mem
  entryCode : RoutineGrant base entry s.mem
  keyCode : RoutineGrant base Crypto.HMACSHA256.RISCV64.key s.mem
  finishCode : RoutineGrant base finish s.mem
  hashCode : ShaCode (shaAddress base) s.mem
  link : (s.reg 1#5).toNat % 2 = 0
  pc : s.pc = routineAddress base entry
  sp : (s.reg 2#5) = atByte low 912
  key : (s.reg 10#5) = atByte low 1024
  message : (s.reg 11#5) = atByte low 1080
  scratch : (s.reg 12#5) = atByte low 1136
  output : (s.reg 13#5) = dst
  first : valid salt
  second : valid ikm
  saltAt : EncodedByteList s.mem (atByte low 1024) (block salt)
  ikmAt : EncodedByteList s.mem (atByte low 1080) (block ikm)
  size : s.mem.read64 (atByte low 1136) = 160

namespace DirectCall

variable (p : DirectCall base low dst s salt ikm)
include p

theorem args : DirectArgs low dst s := ⟨p.sp,p.key,p.message,p.scratch,p.output⟩

theorem hmac : EntryCall base s (block salt) (block ikm) 56 56 160 := by
  have h := p.args
  have grants := directResources p.area h p.access
  refine ⟨grants, p.pc, p.link, layout p.first, layout p.second, ?_, ?_, Nat.le_refl _, Nat.le_refl _,
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, p.entryCode, p.keyCode,
    p.finishCode, p.hashCode⟩
  · change 56 < 2^64; decide
  · change 56 < 2^64; decide
  · rw [count p.first];decide
  · rw [count p.second];decide
  · rw [h.salt]
    exact p.saltAt
  · rw [h.ikm]
    exact p.ikmAt
  · rw [h.scratch]; exact p.size

end DirectCall

open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64.Native

structure ChildEffect (low dst : BitVec 64) (s t : CPU) (salt ikm : Argument) : Prop where
  preserved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  pc : t.pc = s.reg 1#5
  sp : (t.reg 2#5) = atByte low 912
  status : (t.reg 10#5) = 0
  result : ∀ i : Fin 32, (reference salt ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte dst i.val)))
  frame : ∀ p, ¬ within low 912 p → ¬ within (atByte low 1136) 160 p → ¬ within dst 32 p →
    t.mem.cells p = s.mem.cells p

def Inner (base : BitVec 64) (s : CPU) (salt ikm : Argument) (inner : List (List Access)) :=
  EntryTrace base s (block salt) (block ikm) 160 inner

theorem child {q : Scope} {m : SailPort.Machine} (P : Platform q) (F : LocalFetch q base)
    (v : Match q m s) (h : Loaded q base s) (p : DirectCall base low dst s salt ikm) :
    ∃ t inner out, Run m inner out ∧ Match q out t ∧ Frame q m out ∧
      (∀ e ∈ inner, ∀ a ∈ e, GrantAt q a) ∧
      ProgramExecution base s inner t ∧
      Inner base s salt ikm inner ∧ inner.length ≤ 21545 ∧
      ChildEffect low dst s t salt ikm := by
  obtain ⟨t,inner,run,bound,⟨status,sp,link,regs,output⟩,trace⟩ := entry_execution_from_caller p.hmac
  simp only [Crypto.Reference.hmacSha256,if_neg (Nat.not_lt.mpr (room p.second)),
    Crypto.Reference.hmacInner_length] at output
  rw [count p.first,count p.second] at bound
  obtain ⟨out,ran,agree,frame,grants⟩ := path P F v h run
  refine ⟨t,inner,out,ran,agree,frame,grants,run,trace,bound,regs,link,
    sp.trans p.sp,?_,?_,?_⟩
  · rw [status]
    change BitVec.ofNat 64 (Crypto.Reference.hkdfExtract _ _ 160).status = _
    rw [success salt p.second]
    rfl
  · intro i
    have value := output.1
    rw [p.output] at value
    have atI := congrArg (fun v => v[i.val]'i.isLt) value
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at atI
    rw [byte_at,atByte,atI]
    rfl
  · intro a stk scratch dstAway
    apply output.2.2 a
    · rw [p.args.workspace]
      exact fun h => stk (p.area.stack.sub (by decide) (by decide) a h)
    · rw [entryScratchWritten,p.scratch,count p.second]
      have eq : atByte low 1136 + 8#64 = atByte low 1144 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 1144 120).Contains a at hit
      apply scratch
      change (slice low 1136 160).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      omega
    · rw [entryMac,p.output]
      exact dstAway

theorem public_log {t : CPU} {salt' ikm' : Argument} {xs ys : List (List Access)}
    (p : DirectCall base low dst s salt ikm) (r : DirectCall base low dst t salt' ikm')
    (link : s.reg 1#5 = t.reg 1#5)
    (l : Inner base s salt ikm xs) (u : Inner base t salt' ikm' ys) :
    xs = ys :=
  entry_same_trace l u
    ⟨p.pc.trans r.pc.symm,p.sp.trans r.sp.symm,link,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,(count p.first).trans (count r.first).symm,rfl,(count p.second).trans (count r.second).symm⟩

#print axioms child
#print axioms public_log

end Quic.FinishedMac.RISCV64.Direct
