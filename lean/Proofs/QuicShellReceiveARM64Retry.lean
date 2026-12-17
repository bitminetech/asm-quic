import Proofs.QuicShellReceiveARM64Exit
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

structure Decoded (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (t : State) : Prop
    extends LoopState os p s w (extended past i off fd (.received d)) i (off+d.size)
      (adapterRet (profile os)) t where
  hit : w.sockets[i]? = some fd
  handle : reg t 22 = fd

theorem back_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s) {d : Datagram}
    (h : Decoded .linux p s w past i off fd d u) :
    ∃ t, Segment (engine .linux p env) p.ret u (backPlan p .linuxArm) t ∧
      Cursor .linux p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  have g := e.geometry
  have atPC : u.pc = plus p.entry 200 := h.pc
  let v : State := {u with pc := plus p.entry 64}
  have eqv : op17ffffde u = v := by
    unfold op17ffffde v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have jump : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 200 4 .none] v := by
    have ev : observe u (.b (-136)) = ⟨plus p.entry 200,4,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := u) e h.broad ⟨50,by decide⟩
      (.b (-136)) (by rfl) atPC h.live (by intro eq;cases eq) ?_) ev
    rw [op17ffffde_eq _ u,eqv]
    exact .nil _
  exact ⟨v,jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩,
    fun _ x hit => h.handle.trans (uniq x hit)⟩⟩

theorem next_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s) (fd : Word)
    (h : LoopState .linux p s w past i off 204 u) :
    ∃ t, Segment (engine .linux p env) p.ret u (failedPlan p .linuxArm) t ∧
      Cursor .linux p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  have g := e.geometry
  let t1 := op910006b5 u
  have pc0 : u.pc = plus p.entry 204 := h.pc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) = ⟨plus p.entry 204,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 208 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 204 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨51,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910006b5_eq _ u]
    exact .nil _
  have atPC : t1.pc = plus p.entry 208 := loc
  let v : State := {t1 with pc := plus p.entry 40}
  have eqv : op17ffffd6 t1 = v := by
    unfold op17ffffd6 v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have jump : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxArm p 208 4 .none] v := by
    have ev : observe t1 (.b (-168)) = ⟨plus p.entry 208,4,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨52,by decide⟩
      (.b (-168)) (by rfl) atPC h.live (by intro eq;cases eq) ?_) ev
    rw [op17ffffd6_eq _ t1,eqv]
    exact .nil _
  have idx : reg u 21+1 = BitVec.ofNat 64 (i+1) := by rw [h.index,inc]
  exact ⟨v,run.append jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,idx,h.log.failed⟩,by simp⟩⟩


theorem back_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s) {d : Datagram}
    (h : Decoded .macos p s w past i off fd d u) :
    ∃ t, Segment (engine .macos p env) p.ret u (backPlan p .macosArm) t ∧
      Cursor .macos p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  have g := e.geometry
  have atPC : u.pc = plus p.entry 192 := h.pc
  let v : State := {u with pc := plus p.entry 64}
  have eqv : op17ffffe0 u = v := by
    unfold op17ffffe0 v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have jump : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 192 4 .none] v := by
    have ev : observe u (.b (-128)) = ⟨plus p.entry 192,4,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := u) e h.broad ⟨48,by decide⟩
      (.b (-128)) (by rfl) atPC h.live (by intro eq;cases eq) ?_) ev
    rw [op17ffffe0_eq _ u,eqv]
    exact .nil _
  exact ⟨v,jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩,
    fun _ x hit => h.handle.trans (uniq x hit)⟩⟩

theorem next_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s) (fd : Word)
    (h : LoopState .macos p s w past i off 196 u) :
    ∃ t, Segment (engine .macos p env) p.ret u (failedPlan p .macosArm) t ∧
      Cursor .macos p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  have g := e.geometry
  let t1 := op910006b5 u
  have pc0 : u.pc = plus p.entry 196 := h.pc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) = ⟨plus p.entry 196,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 200 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 196 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨49,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910006b5_eq _ u]
    exact .nil _
  have atPC : t1.pc = plus p.entry 200 := loc
  let v : State := {t1 with pc := plus p.entry 40}
  have eqv : op17ffffd8 t1 = v := by
    unfold op17ffffd8 v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have jump : Segment (engine .macos p env) p.ret t1 [cpu .receive .macosArm p 200 4 .none] v := by
    have ev : observe t1 (.b (-160)) = ⟨plus p.entry 200,4,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨50,by decide⟩
      (.b (-160)) (by rfl) atPC h.live (by intro eq;cases eq) ?_) ev
    rw [op17ffffd8_eq _ t1,eqv]
    exact .nil _
  have idx : reg u 21+1 = BitVec.ofNat 64 (i+1) := by rw [h.index,inc]
  exact ⟨v,run.append jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,idx,h.log.failed⟩,by simp⟩⟩


theorem back_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s) {d : Datagram}
    (h : Decoded .windows p s w past i off fd d u) :
    ∃ t, Segment (engine .windows p env) p.ret u (backPlan p .windowsArm) t ∧
      Cursor .windows p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  have g := e.geometry
  have atPC : u.pc = plus p.entry 200 := h.pc
  let v : State := {u with pc := plus p.entry 64}
  have eqv : op17ffffde u = v := by
    unfold op17ffffde v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have jump : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 200 4 .none] v := by
    have ev : observe u (.b (-136)) = ⟨plus p.entry 200,4,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := u) e h.broad ⟨50,by decide⟩
      (.b (-136)) (by rfl) atPC h.live (by intro eq;cases eq) ?_) ev
    rw [op17ffffde_eq _ u,eqv]
    exact .nil _
  exact ⟨v,jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩,
    fun _ x hit => h.handle.trans (uniq x hit)⟩⟩

theorem next_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s) (fd : Word)
    (h : LoopState .windows p s w past i off 204 u) :
    ∃ t, Segment (engine .windows p env) p.ret u (failedPlan p .windowsArm) t ∧
      Cursor .windows p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  have g := e.geometry
  let t1 := op910006b5 u
  have pc0 : u.pc = plus p.entry 204 := h.pc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) = ⟨plus p.entry 204,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 208 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 204 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨51,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910006b5_eq _ u]
    exact .nil _
  have atPC : t1.pc = plus p.entry 208 := loc
  let v : State := {t1 with pc := plus p.entry 40}
  have eqv : op17ffffd6 t1 = v := by
    unfold op17ffffd6 v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have jump : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsArm p 208 4 .none] v := by
    have ev : observe t1 (.b (-168)) = ⟨plus p.entry 208,4,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨52,by decide⟩
      (.b (-168)) (by rfl) atPC h.live (by intro eq;cases eq) ?_) ev
    rw [op17ffffd6_eq _ t1,eqv]
    exact .nil _
  have idx : reg u 21+1 = BitVec.ofNat 64 (i+1) := by rw [h.index,inc]
  exact ⟨v,run.append jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,idx,h.log.failed⟩,by simp⟩⟩


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
