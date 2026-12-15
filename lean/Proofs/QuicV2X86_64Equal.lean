import Proofs.QuicV2X86_64Initial
import Proofs.QuicV2X86_64Close

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t : Cpu} {x : Nat}

theorem dispatch (a : Call os) (w : Work a s.mem) (pc : s.rip = a.key.base+45)
    (sp : s.regs.rsp = fp a.key+8) (live : s.ms = none) (stable : ambient s = ambient a.s)
    (rbx : s.regs.rbx = a.key.wire) (rbp : s.regs.rbp = a.key.extent+a.key.wire)
    (r12 : s.regs.r12 = a.key.out)
    (width : s.mem.readSize .q (fp a.key+56) = BitVec.ofNat 64 a.key.first)
    (value : s.mem.readSize .q (fp a.key+64) = BitVec.ofNat 64 x)
    (fitsFirst : fits a.key.extent a.key.first)
    (ref : Quic.Vget.reference a.bytes = .ok (a.key.first,x,a.bytes.drop a.key.first)) :
    ∃ t, Route a.key.base s (restPlan a.key)
      (if fits a.key.extent a.key.first ∧ a.key.first < a.key.extent.toNat then [a.key.base+139] else [])
      t ∧ Exit a t := by
  obtain ⟨path,_,run,same⟩ := segment (dispatchWalk _ s pc sp) (dispatchSafe a.grants) w.body live a.code
  let u := dispatchCpu a.key s
  have src : s.mem.readSize .q (s.regs.rsp+48)+s.regs.rbx = cursor a.key := by
    rw [sp,show fp a.key+8+48 = fp a.key+56 by simp [BitVec.add_assoc],width,rbx,BitVec.add_comm];rfl
  have last : s.regs.rbp = a.key.wire + a.key.extent := rbp.trans (BitVec.add_comm ..)
  have branch : u.rip = if ¬ a.key.first < a.key.extent.toNat then a.key.base+169 else a.key.base+66 := by
    change (if ¬ (s.mem.readSize .q (s.regs.rsp+48)+s.regs.rbx).toNat < s.regs.rbp.toNat then _ else _) = _
    rw [src,last,a.cursorNat fitsFirst.2,a.endNat]
    simp only [Nat.add_lt_add_iff_left]
  rw [restPlan,if_pos fitsFirst]
  by_cases more : a.key.first < a.key.extent.toNat
  · rw [if_pos more,if_pos (And.intro fitsFirst more)]
    have r13 : u.regs.r13 = BitVec.ofNat 64 x := by
      change s.mem.readSize .q (s.regs.rsp+56) = _
      rw [sp,show fp a.key+8+56 = fp a.key+64 by simp [BitVec.add_assoc],value]
    have e : Ready a x u :=
      ⟨branch.trans (if_neg (fun h => h more)),sp,same.trans stable,run,w,rbx,r12,r13,src,last,more,ref⟩
    obtain ⟨t,tail,exit⟩ := second e
    exact ⟨t,path.append tail,exit⟩
  · rw [if_neg more,if_neg (fun h => more h.2)]
    have len : a.bytes.length = a.key.extent.toNat := by simp [Call.bytes,wireBytes]
    have empty : a.bytes.drop a.key.first = [] := List.drop_eq_nil_of_le (by rw [len];omega)
    have failure := Decode.failed_second ref (by rw [empty];rfl)
    obtain ⟨t,tail,exit⟩ := badRoute (s := u) w failure (branch.trans (if_pos more)) sp run (same.trans stable)
    exact ⟨t,path.append tail,exit⟩

theorem total (os : OS) : Registered.Total (model os) := by
  intro raw
  let a : Call os := raw
  obtain ⟨s,path,entry,arg,rbx,rbp,r12⟩ := start a
  have eq : Quic.Vget.width a.key.extent s.mem.read a.key.wire = a.key.first :=
    Decode.same_width entry.work.bytes
  obtain ⟨t,d⟩ := invoke entry arg entry.work.bytes eq
  have testedPath (w : Work a t.mem) :
      Route a.key.base a.s (firstPlan a.key) [a.key.base+36] (tested a.key t) ∧
        (tested a.key t).ms = none ∧ ambient (tested a.key t) = ambient a.s := by
    obtain ⟨steps,_,live,same⟩ := segment (testWalk a.key t d.pc) (testSafe a.grants) w.body d.live a.code
    exact ⟨(path.append d.route).append steps,live,same.trans (d.stable.trans entry.stable)⟩
  have status := d.status
  have mem := d.memory
  by_cases h : fits a.key.extent a.key.first
  · have f : Decode.Fits a.key.extent (Quic.Vget.width a.key.extent a.s.mem.read a.key.wire) := h
    obtain ⟨x,ref⟩ := Decode.success f
    change Quic.Vget.reference a.bytes = .ok (a.key.first,x,a.bytes.drop a.key.first) at ref
    rw [ref] at status mem
    dsimp only at status mem
    have w : Work a t.mem := mem.symm ▸ entry.work.pair _ _
    obtain ⟨steps,live,same⟩ := testedPath w
    obtain ⟨width,value,_⟩ := pairReads a.key s.mem (BitVec.ofNat 64 a.key.first) (BitVec.ofNat 64 x)
    rw [← mem] at width value
    have pc : (tested a.key t).rip = a.key.base+45 := by simp [tested,status]
    obtain ⟨u,tail,exit⟩ := dispatch a (s := tested a.key t) w pc d.stack live same
      (d.rbx.trans rbx) (d.rbp.trans rbp) (d.r12.trans r12) width value h ref
    exact witness a (steps.append tail) exit
  · have ref : Quic.Vget.reference a.bytes = .error 2 :=
      Decode.failure (n := a.key.extent) (f := a.s.mem.read) (a := a.key.wire) h
    rw [ref] at status mem
    dsimp only at status mem
    have w : Work a t.mem := mem.symm ▸ entry.work
    obtain ⟨steps,live,same⟩ := testedPath w
    have err : t.regs.rax = 2 := status
    have pc : (tested a.key t).rip = a.key.base+204 := by simp [tested,err]
    have exit := errExit (s := tested a.key t) w (Decode.failed_first ref) pc d.stack live same err
    refine witness a ?_ exit
    rw [restPlan,if_neg h,List.append_nil,links,if_neg (fun h' => h h'.1)]
    exact steps

theorem linux_equal : LinuxExpected :=
  Registered.complete (model .linux) Quic.Vget.X86_64.linux_equal (total .linux)
theorem macos_equal : MacosExpected :=
  Registered.complete (model .macos) Quic.Vget.X86_64.macos_equal (total .macos)
theorem windows_equal : WindowsExpected :=
  Registered.complete (model .windows) Quic.Vget.X86_64.windows_equal (total .windows)

#print axioms linux_equal
#print axioms macos_equal
#print axioms windows_equal

end Quic.V2.X86_64
