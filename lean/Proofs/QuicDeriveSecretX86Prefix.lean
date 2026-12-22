import Proofs.QuicDeriveSecretX86Scalar
import Proofs.QuicDeriveSecretX86Resume
namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

def prefixLog (base sp : Val) := saveLog base sp 6 ++
  [⟨base+10,4,[]⟩,⟨base+14,3,[]⟩,⟨base+17,3,[]⟩,⟨base+20,4,[(.write,sp-88,8)]⟩,
   ⟨base+24,5,[(.write,sp-88+8,8)]⟩,⟨base+29,3,[]⟩,⟨base+32,5,[(.write,sp-88-8,8)]⟩]

theorem prefixPath (e : Entry link base s) :
    Path base s (prefixLog base s.regs.rsp) (child s) := by
  let v10 := afterPush .currentUnix s 6
  have code := prologueImage e 6 (by decide)
  have pc10 : v10.rip = base+10 := congrArg (· + 10) e.pc
  have p10 := single10 (s:=v10) code pc10 e.running
  let v14 := op10 v10
  have sp14 : v14.regs.rsp = s.regs.rsp - 88 := by
    change s.regs.rsp - 48 - 40 = _
    rw [BitVec.sub_sub];rfl
  have slot : v14.regs.rsp+8 = spillAddress s 10 := by
    rw [sp14]
    change s.regs.rsp-88+8 = s.regs.rsp-80
    bv_omega
  have afterFirst : readsImage (firstMem s).read base x86Image := by
    intro i hi
    have fr := (e.codeSeparate i (by rwa [imageLength] at hi)).1
    refine (writeAway e _ _ _ (n:=11) (by decide) (by decide) ?_).trans (code i hi)
    have := e.stackLower
    unfold offset stackFree outside at *
    omega
  have afterBoth : readsImage (savedArgs s).read base x86Image := by
    intro i hi
    have fr := (e.codeSeparate i (by rwa [imageLength] at hi)).1
    refine (writeAway e _ _ _ (n:=10) (by decide) (by decide) ?_).trans (afterFirst i hi)
    have := e.stackLower
    unfold offset stackFree outside at *
    omega
  have pc14 : v14.rip = base+14 := by
    change v10.rip+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p14 := single14 (s:=v14) code pc14 e.running
  let v17 := op14 v14
  have pc17 : v17.rip = base+17 := by
    change v14.rip+3 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p17 := single17 (s:=v17) code pc17 e.running
  let v20 := op17 v17
  have pc20 : v20.rip = base+20 := by
    change v17.rip+3 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=v20) code pc20 e.running
  let v24 := op20 v20
  have pc24 : v24.rip = base+24 := by
    change v20.rip+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have mem24 : v24.mem = firstMem s := by
    change (spills s 6).writeSize .q v14.regs.rsp s.regs.rdx = _
    rw [sp14];rfl
  have code24 : readsImage v24.mem.read base x86Image := by rw [mem24];exact afterFirst
  have p24 := single24 (s:=v24) code24 pc24 e.running
  let v29 := op24 v24
  have pc29 : v29.rip = base+29 := by
    change v24.rip+5 = _
    rw [pc24,BitVec.add_assoc];rfl
  have mem29 : v29.mem = savedArgs s := by
    change v24.mem.writeSize .q (v14.regs.rsp+8) s.regs.rcx = _
    rw [mem24,slot];rfl
  have code29 : readsImage v29.mem.read base x86Image := by rw [mem29];exact afterBoth
  have p29 := single29 (s:=v29) code29 pc29 e.running
  let v32 := op29 v29
  have pc32 : v32.rip = base+32 := by
    change v29.rip+3 = _
    rw [pc29,BitVec.add_assoc];rfl
  have can : canonical (hashPC s.rip) = true := by
    have h := e.hashValid 0 (by cases link <;> decide)
    simp [offset] at h
    rwa [e.pc]
  have sp : v32.regs.rsp = s.regs.rsp-88 := sp14
  have call : step ⟨.call (.rel (-469)),5⟩ v32 = child s := by
    have resume : v32.rip + 5#64 = s.rip + 37 := by rw [pc32,BitVec.add_assoc,e.pc];rfl
    rw [call_effect v32 (-469) e.running (by rw [resume]; exact can), resume]
    change {v32 with regs := {v32.regs with rsp := v32.regs.rsp - 8}, rip := hashPC s.rip, mem := v29.mem.writeSize .q (v32.regs.rsp - 8) (s.rip + 37)} = _
    rw [sp,mem29,BitVec.sub_sub]
    rfl
  have p32 := one (s:=v32) (off:=32) code29 (by decide +kernel) pc32 e.running dec32 call
  unfold observe at p32
  rw [pc32,sp] at p32
  have sp20 : v20.regs.rsp = s.regs.rsp-88 := sp14
  have sp24 : v24.regs.rsp = s.regs.rsp-88 := sp14
  rw [sp20] at p20
  rw [sp24] at p24
  exact (savePath e 6 (by decide)).trans
    (p10.trans (p14.trans (p17.trans (p20.trans (p24.trans (p29.trans p32))))))

#print axioms prefixPath
end Quic.DeriveSecret.X86_64
