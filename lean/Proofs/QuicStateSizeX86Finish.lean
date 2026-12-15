import Proofs.QuicStateSizeX86Restore

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.Layout (status)

theorem writeBack (e : Entry os l a) (y : Cpu) (pc : y.rip = addr l.actualEntry 52)
    (sp : y.regs.rsp = addr (work a.cpu) 8) (live : y.ms = none)
    (env : ambient y = ambient a.cpu) (dst : y.regs.rbx = a.cpu.regs.rsi)
    (r : Quic.Layout.Result) (good : reference (cfg a.cpu) = .layout r)
    (mem : y.mem = laidOut l.actualEntry a.cpu (.layout r)) :
    ∃ t, Fetched l.actualEntry y
      ((([⟨52,5,.stack false 56 8⟩,⟨57,3,.output⟩] : List Site) ++ popPlan).map (Site.event os.profile (buffers l a))) t ∧
      t.mem = finalMem l.actualEntry a.cpu ∧ t.regs.rax = y.regs.rax ∧ savedFrame a.cpu t := by
    let s := a.cpu
    let b := l.actualEntry
    have f : MemoryFrame (allowed s) s.mem y.mem := by
      rw [mem]; exact (safeAfter e _).weaken (fun _ h => Or.inl h)
    have ptr : y.regs.rsp + 48 = addr (work s) 56 := by rw [sp]; unfold s addr; bv_omega
    let w := BitVec.ofNat 64 r.stateSize
    let z := atPC b 57 (write y .rcx w)
    let done := atPC b 60 (store z .q s.regs.rsi w)
    have rd : Fetched b y [Site.event os.profile (buffers l a) ⟨52,5,.stack false 56 8⟩] z := by
      refine each (u := y) e 52 (by decide) pc live f (fun h => False.elim ((by decide : 52 ≠ (74 : Nat)) h)) ?_ ?_
      · have read : y.mem.readSize .q (y.regs.rsp+48) = w := by
          rw [ptr,mem]; exact firstWord _ _ r
        exact congrArg (fun v => atPC b 57 (write y .rcx v)) read
      · have ss : stackSize os.profile = 144 := by cases os <;> rfl
        simp [observe,listedInstr,Ea.addr,Ea.offset,Cpu.getReg,Regs.get,Site.event,stackBase,ss,buffers,
          pc,addr,b,s,work,Size.bytes]
        rw [sp]; unfold addr work; bv_omega
    have wr : Fetched b z [Site.event os.profile (buffers l a) ⟨57,3,.output⟩] done := by
      refine each (u := z) e 57 (by decide) rfl live f (fun h => False.elim ((by decide : 57 ≠ (74 : Nat)) h)) ?_ ?_
      · exact congrArg (fun v => atPC b 60 (store z .q v w)) dst
      · simp [observe,listedInstr,Ea.addr,Ea.offset,Cpu.getReg,Regs.get,Site.event,buffers,z,write,
          Regs.set,atPC,addr,b,Size.bytes]
        exact dst
    have updated : done.mem = finalMem b s := by
      change y.mem.writeSize .q s.regs.rsi w = _
      rw [mem,finalMem,output,good]
    obtain ⟨t,run,effects⟩ := restore e done rfl sp live env updated
    exact ⟨t,rd.append (wr.append run),effects⟩

theorem finish (e : Entry os l a) {u : Cpu}
    (out : Returned (registered os) l a (child l.actualEntry a.cpu) u) :
    ∃ t, Fetched l.actualEntry u
      ((postPlan (success (cfg a.cpu))).map (Site.event os.profile (buffers l a))) t ∧
      t.mem = finalMem l.actualEntry a.cpu ∧ t.regs.rax = u.regs.rax ∧ savedFrame a.cpu t := by
  let b := l.actualEntry
  let s := a.cpu
  have pc : u.rip = addr b 47 := by
    refine out.abi.1.trans ?_
    change a.child.actualCall + 5 = _
    rw [(locations e).2,BitVec.add_assoc]; rfl
  have sp : u.regs.rsp = addr (work a.cpu) 8 := by
    refine out.abi.2.1.trans ?_
    change addr (work a.cpu) 0 + 8 = _
    simp [addr]
  have live : u.ms = none := out.abi.2.2.1
  have env : ambient u = ambient s := out.abi.2.2.2.2
  have dst : u.regs.rbx = s.regs.rsi := congrArg Prod.fst out.abi.2.2.2.1
  have result : u.regs.rax = BitVec.ofNat 64 (status (reference (cfg s))) := Option.some.inj out.status
  have mem : u.mem = laidOut b s (reference (cfg s)) := returnedMem e out
  have f : MemoryFrame (allowed s) s.mem u.mem := by
    rw [mem]; exact (safeAfter e _).weaken (fun _ h => Or.inl h)
  let x := scalar b u 47
  have p : Fetched b u [Site.event os.profile (buffers l a) ⟨47,3,.none⟩] x := by
    refine each (u := u) e 47 (by decide) pc live f (by intro h; contradiction) rfl ?_
    change Observation.mk u.rip [⟨.fetch,u.rip,3⟩] [] [] = _
    rw [pc]; rfl
  have zero : x.flags.zf = decide (u.regs.rax = 0) := by
    have h := Quic.Layout.X86_64.testEqual u.regs.rax u.regs.rax u.undefBit.1 u.flags
    rw [BitVec.and_self] at h
    exact h
  have branch : Fetched b x [Site.event os.profile (buffers l a) ⟨50,2,.none⟩]
      (atPC b (if success (cfg s) then 52 else 60) x) := by
    refine each (u := x) e 50 (by decide) rfl live f (by intro h; contradiction) ?_ rfl
    have h : x.flags.zf = success (cfg s) := by
      rw [zero,result]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,successful]
    change atPC b (if x.flags.zf then 52 else 60) x = _
    rw [h]
  rcases outcomes (cfg s) with bad|⟨r,good,_⟩
  · have no : success (cfg s) = false := by rw [success,output,bad]; rfl
    rw [no] at branch
    have unchanged : u.mem = finalMem b s := by
      rw [mem,finalMem,output,bad]
    obtain ⟨t,run,done⟩ := restore e (atPC b 60 x) rfl sp live env unchanged
    refine ⟨t,?_,done⟩
    change Fetched b u ((postPlan (success (cfg s))).map _) t
    rw [no]
    exact p.append (branch.append run)
  · have ok : success (cfg s) = true := by rw [success,output,good]; rfl
    rw [ok] at branch
    rw [good] at mem
    obtain ⟨t,run,effects⟩ := writeBack e (atPC b 52 x) rfl sp live env dst r good mem
    refine ⟨t,?_,effects⟩
    change Fetched b u ((postPlan (success (cfg s))).map _) t
    rw [ok]
    exact p.append (branch.append run)

end Quic.StateSize.X86_64
