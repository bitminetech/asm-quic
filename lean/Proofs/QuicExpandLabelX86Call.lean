import Proofs.QuicExpandLabelX86Area

namespace Quic.ExpandLabel.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64
open Crypto.Reference (hkdfBlockCount hkdfExpand)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Quic.HkdfExtract (atByte within Stack slice plus)
open Quic.HkdfExtract.X86_64 (Grants Images Run path)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : Val} {s t u : Cpu} {x y : Input}

structure Prepared (base low : Val) (s : Cpu) (x : Input) : Prop where
  area : Area base low
  staged : Staged low 896 (byteView s.mem) x
  sp : s.regs.get .rsp = atByte low 856
  keyAt : s.regs.get .rdi = atByte low 896
  infoAt : s.regs.get .rsi = atByte low 952
  lenAt : s.regs.get .rdx = atByte low 1056
  workAt : s.regs.get .rcx = atByte low 1064
  outAt : s.regs.get .r8 = atByte low 1272
  pc : s.rip = routineAddress base expand
  live : s.ms = none
  direction : s.flags.df = false
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  images : Images base s.mem

theorem Prepared.call (p : Prepared base low s x) :
    ExpandCall base (grants base low).authority s (buffers low 864 896)
      (Quic.ExpandLabel.key x) (info x) x.length := by
  have a := p.area
  have v := a.stack
  have l : Layout low 1440 864 896 := ⟨v,by decide,by decide,by decide⟩
  have k : Crypto.HMACSHA256.X86_64.key ∈ localBodies := by simp [localBodies]
  have f : finish ∈ localBodies := by simp [localBodies]
  have e : expand ∈ localBodies := by simp [localBodies]
  have slot : returnSlot s = slice low 856 8 := by rw [returnSlot,p.sp];rfl
  refine ⟨?_,p.staged.data,l.valid a.readOnly,?_,?_,?_,?_,?_,?_,?_,p.pc,p.live,p.direction,p.target,
    p.images.bodies _ e,p.images.bodies _ k,p.images.bodies _ f,p.images.sha,?_,
    a.codeEnd _ k,a.codeEnd _ f,a.shaEnd,?_,?_,?_,fun _ h => .inl (.inl (.inr (.inr (.inr h)))),
    fun p h => a.blocked p (.inr (.inr (.inr h))),a.allowed,
    fun _ h => .inl (.inr (.inl h)),fun _ h => .inl (.inr (.inr (.inl h))),
    a.slot 1056 8 (by decide) (by decide) (fun _ h => .inl (.inr (.inr (.inr h)))),
    fun _ h => .inr (.inl h),?_,
    a.slot 1272 88 (by decide) (by decide) (fun _ h => .inr (.inr (.inl h))),?_,
    fun _ h => .inr (.inr (.inr h)),?_,?_⟩
  · simp only [expandBuffers,p.sp,p.keyAt,p.infoAt,p.lenAt,p.workAt,p.outAt]
    have sp : atByte low 856 - 856#64 = atByte low 0 := by simp [atByte,BitVec.add_sub_cancel]
    rw [sp]
    rfl
  · rw [p.sp,v.index (by decide)];omega
  · rw [p.sp];exact v.mod16 (by decide)
  · exact v.mod8 (i:=896) (by decide) (by decide)
  · exact v.mod8 (i:=952) (by decide) (by decide)
  · exact v.mod8 (i:=1056) (by decide) (by decide)
  · exact v.mod8 (i:=1064) (by decide) (by decide)
  · exact v.mod8 (i:=1272) (by decide) (by decide)
  · intro i hi
    have hit : text base (routineAddress base expand + BitVec.ofNat 64 i) :=
      .inl (caller_region_contains_offset ⟨_,_⟩ (a.codeEnd _ e) i hi)
    exact ⟨a.textValid _ hit,hit,a.blocked _ hit⟩
  · intro i hi
    have hit : text base (routineAddress base Crypto.HMACSHA256.X86_64.key + BitVec.ofNat 64 i) :=
      .inr (.inl (caller_region_contains_offset ⟨_,_⟩ (a.codeEnd _ k) i hi))
    exact ⟨hit,a.blocked _ hit⟩
  · intro i hi
    have hit : text base (routineAddress base finish + BitVec.ofNat 64 i) :=
      .inr (.inr (.inl (caller_region_contains_offset ⟨_,_⟩ (a.codeEnd _ f) i hi)))
    exact ⟨hit,a.blocked _ hit⟩
  · intro i hi
    exact .inr (.inr (.inr (caller_region_contains_offset (imageRegion (shaAddress base)) a.shaEnd i
      (Nat.lt_of_lt_of_le hi (by decide +kernel : codeEnd ≤ image.size)))))
  · exact fun p h => ⟨.inl h,fun j => v.disjoint (i:=1064) (j:=208) (k:=856) (l:=8)
      (by decide) (by decide) (by decide) p ⟨h,j⟩⟩
  · exact fun p h => ⟨.inr (.inl h),fun j => v.disjoint (i:=1272) (j:=88) (k:=856) (l:=8)
      (by decide) (by decide) (by decide) p ⟨h,j⟩⟩
  · rw [slot];exact fun _ h off => ⟨.inr (.inr h),off⟩
  · rw [slot];exact fun _ h w => w.2 h

def invocation (p : Prepared base low s x) : ExpandInvocation base :=
  ⟨s,buffers low 864 896,Quic.ExpandLabel.key x,info x,x.length,(grants base low).authority,
    p.call,rights base low⟩

theorem budget (h : Admitted x) :
    pairBound (Quic.ExpandLabel.key x).bytes.size (info x).bytes.size x.length ≤ 95000 := by
  have size := infoBound h
  have count := (limits h).2.2
  have bound : expandBlockBound (info x).bytes.size ≤ 43800 := by
    have all : ∀ j : Fin 75, expandBlockBound j.val ≤ 43800 := by decide +kernel
    exact all ⟨(info x).bytes.size, by omega⟩
  have loops := Nat.mul_le_mul count bound
  rw [pairBound,startBound,keySize h]
  have cap : keyStepBound 32 ≤ 5000 := by decide
  omega

end Quic.ExpandLabel.X86_64
