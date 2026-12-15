import Proofs.QuicSetLossTimerRFCX86_64Space
import Proofs.QuicDropSpaceRecordsX86Pre
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.Space.Registered (result validIndex)
open Quic.SetLossTimer.RFC9002.X86_64 (SpaceEntry)

theorem spaceValue {n : Nat} (small : n < 3) : result (w n) = w (spaceOffset n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem returnSpace (h : Nested c d s) (pc : s.rip = c.a.b.base-2656)
    (x : s.regs.rdi = arg c.key) (y : s.regs.rsi = out c.key)
    (slot : s.mem.readSize .q (arg c.key) = w c.a.q.space)
    (lr : s.mem.readSize .q s.regs.rsp = c.a.b.base+186) :
    ∃ t, Route c.a.b.base s (widen (spaceTrace c.key) [3,7,6,3,2,1]) t ∧ Config c d t ∧
      t.rip = c.a.b.base+186 ∧ t.mem.readSize .q (out c.key) = w (spaceOffset c.a.q.space) := by
  have input : Quic.Space.X86_64.input s = w c.a.q.space := by
    change s.mem.readSize .q s.regs.rdi = _
    rw [x,slot]
  have small := c.valid.layout.spaceBound
  have e : SpaceEntry (c.a.b.base-2656) s := by
    refine ⟨h.live,pc,h.mem.code.space,?_,?_,?_,?_⟩
    · rw [input,validIndex,wn (by omega)];exact small
    · rw [lr];exact c.canonicalCode.1 186 (by decide)
    · rw [h.sp,y];exact fun i j hi hj => (frameSeparate c.key).1 i hi j hj
    · rw [y];exact protectedOut c (spaceCode c.a.b) (by simp)
  obtain ⟨xs,t,path,trace,mem,ip,sp,ok,_,same,stable⟩ :=
    Quic.SetLossTimer.RFC9002.X86_64.SpaceLeaf.equal _ s e
  rw [x,y,h.sp] at trace
  rw [trace] at path
  rw [lr] at ip
  rw [y,input,spaceValue small] at mem
  have ctx : Context c d 6 t.mem := by rw [mem];exact h.mem.putOut _
  refine ⟨t,Route.space e lr path rfl ?_ ip,h.restore ctx ok stable sp same,ip,?_⟩
  · intro ev he
    simp only [spaceTrace,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [show c.key.b.base = c.a.b.base from rfl] <;> bv_omega
  · rw [mem];exact Quic.TPInt.X86_64.read_write_word _ _ _

theorem spaceWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+163) (sp : s.regs.rsp = fp k+8) :
    walk k (spaceRows k) s (along k (spaceRows k) s) := by
  simp (config := {decide := true}) [spaceRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,arg,link,out]
  all_goals repeat' first | apply And.intro | bv_omega

theorem invokeSpace (h : Config c d s)
    (pc : s.rip = c.a.b.base+163) :
    ∃ t, Route c.a.b.base s (events (spaceRows c.key) ++ widen (spaceTrace c.key) [3,7,6,3,2,1]) t ∧ Config c d t ∧
      t.rip = c.a.b.base+186 ∧ t.mem.readSize .q (out c.key) = w (spaceOffset c.a.q.space) := by
  let u := along c.key (spaceRows c.key) s
  have path := spaceWalk c.key s pc h.sp
  obtain ⟨run,ok,st⟩ := h.toLive.go path (spaceSafe c)
  have sp : s.regs.rsp-8 = link c.key := by rw [h.sp];unfold link;bv_omega
  have a : s.regs.rsp+32 = arg c.key := by rw [h.sp];simp [arg,BitVec.add_assoc]
  have o : s.regs.rsp+40 = out c.key := by rw [h.sp];simp [out,BitVec.add_assoc]
  have mem : u.mem = prepare c.key s.mem (w c.a.q.space) (c.a.b.base+186) := by
    simp (config := {decide := true}) [u,along,spaceRows,write,bare,scalar,Regs.set,addr,offsets,
      h.rbp,prepare,show c.key.b.base = c.a.b.base from rfl]
    change (s.mem.writeSize .q (s.regs.rsp+32) (w c.a.q.space)).writeSize .q (s.regs.rsp-8) (c.a.b.base+186) = _
    rw [a,sp];rfl
  have nx : Nested c d u := ⟨by rw [mem];exact h.mem.startCall _ _,ok,st,sp,h.rbx,h.rbp,h.r15⟩
  obtain ⟨v,l⟩ := prepared c.key s.mem (w c.a.q.space) (c.a.b.base+186)
  obtain ⟨t,p,z⟩ := returnSpace nx rfl a o (by rw [mem];exact v)
    (by rw [nx.sp,mem];exact l)
  exact ⟨t,run.append p,z⟩

end Quic.DropSpaceRecords.X86_64
