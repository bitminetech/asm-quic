import Proofs.QuicShellReceiveX86Exit
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

structure Decoded (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (t : Cpu) : Prop
    extends LoopState os p s w (extended past i off fd (.received d)) i (off+d.size)
      (adapterRet (profile os)) t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.r13 = fd

theorem back_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s) {d : Datagram}
    (h : Decoded .linux p s w past i off fd d u) :
    ∃ t, Segment (engine .linux p env) p.ret u (backPlan p .linuxX86) t ∧
      Cursor .linux p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  have g := e.geometry
  have atPC : u.rip = plus p.entry 164 := h.pc
  let v : Cpu := {u with rip := plus p.entry 42}
  have eqv : opeb84 u = v := by
    unfold opeb84 v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (opeb84 u).rip = true := by
    rw [eqv]
    change canonical (plus p.entry 42) = true
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 42) (w := 1)
      (by change _ ≤ (image .receive .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 164 2 .none] v := by
    have ev : observe u ⟨.jmp (.rel (-124)), 2⟩ = ⟨plus p.entry 164,2,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := u) e h.broad 164 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-124)), 2⟩ (by rfl) atPC h.live ?_) ev
    rw [opeb84_eq u h.live valid,eqv]
    exact .nil _
  exact ⟨v,jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩,
    fun _ x hit => h.handle.trans (uniq x hit)⟩⟩

theorem next_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s) (fd : Word)
    (h : LoopState .linux p s w past i off 166 u) :
    ∃ t, Segment (engine .linux p env) p.ret u (failedPlan p .linuxX86) t ∧
      Cursor .linux p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  have g := e.geometry
  let t1 := op49ffc4 u
  have pc0 : u.rip = plus p.entry 166 := h.pc
  have ev0 : observe u ⟨.un .inc .q (.reg .r12), 3⟩ = ⟨plus p.entry 166,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 169 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 166 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 166 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49ffc4_eq u h.live]
    exact .nil _
  have atPC : t1.rip = plus p.entry 169 := loc
  let v : Cpu := {t1 with rip := plus p.entry 23}
  have eqv : ope969ffffff t1 = v := by
    unfold ope969ffffff v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (ope969ffffff t1).rip = true := by
    rw [eqv]
    change canonical (plus p.entry 23) = true
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 23) (w := 1)
      (by change _ ≤ (image .receive .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxX86 p 169 5 .none] v := by
    have ev : observe t1 ⟨.jmp (.rel (-151)), 5⟩ = ⟨plus p.entry 169,5,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := t1) e h.broad 169 5 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-151)), 5⟩ (by rfl) atPC h.live ?_) ev
    rw [ope969ffffff_eq t1 h.live valid,eqv]
    exact .nil _
  have idx : u.regs.r12+1 = BitVec.ofNat 64 (i+1) := by rw [h.index,inc]
  exact ⟨v,run.append jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,idx,h.log.failed⟩,by simp⟩⟩


theorem back_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s) {d : Datagram}
    (h : Decoded .macos p s w past i off fd d u) :
    ∃ t, Segment (engine .macos p env) p.ret u (backPlan p .macosX86) t ∧
      Cursor .macos p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  have g := e.geometry
  have atPC : u.rip = plus p.entry 158 := h.pc
  let v : Cpu := {u with rip := plus p.entry 42}
  have eqv : opeb8a u = v := by
    unfold opeb8a v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (opeb8a u).rip = true := by
    rw [eqv]
    change canonical (plus p.entry 42) = true
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 42) (w := 1)
      (by change _ ≤ (image .receive .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 158 2 .none] v := by
    have ev : observe u ⟨.jmp (.rel (-118)), 2⟩ = ⟨plus p.entry 158,2,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := u) e h.broad 158 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-118)), 2⟩ (by rfl) atPC h.live ?_) ev
    rw [opeb8a_eq u h.live valid,eqv]
    exact .nil _
  exact ⟨v,jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩,
    fun _ x hit => h.handle.trans (uniq x hit)⟩⟩

theorem next_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s) (fd : Word)
    (h : LoopState .macos p s w past i off 160 u) :
    ∃ t, Segment (engine .macos p env) p.ret u (failedPlan p .macosX86) t ∧
      Cursor .macos p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  have g := e.geometry
  let t1 := op49ffc4 u
  have pc0 : u.rip = plus p.entry 160 := h.pc
  have ev0 : observe u ⟨.un .inc .q (.reg .r12), 3⟩ = ⟨plus p.entry 160,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 163 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 160 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 160 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49ffc4_eq u h.live]
    exact .nil _
  have atPC : t1.rip = plus p.entry 163 := loc
  let v : Cpu := {t1 with rip := plus p.entry 23}
  have eqv : ope96fffffff t1 = v := by
    unfold ope96fffffff v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (ope96fffffff t1).rip = true := by
    rw [eqv]
    change canonical (plus p.entry 23) = true
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 23) (w := 1)
      (by change _ ≤ (image .receive .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : Segment (engine .macos p env) p.ret t1 [cpu .receive .macosX86 p 163 5 .none] v := by
    have ev : observe t1 ⟨.jmp (.rel (-145)), 5⟩ = ⟨plus p.entry 163,5,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := t1) e h.broad 163 5 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-145)), 5⟩ (by rfl) atPC h.live ?_) ev
    rw [ope96fffffff_eq t1 h.live valid,eqv]
    exact .nil _
  have idx : u.regs.r12+1 = BitVec.ofNat 64 (i+1) := by rw [h.index,inc]
  exact ⟨v,run.append jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,idx,h.log.failed⟩,by simp⟩⟩


theorem back_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s) {d : Datagram}
    (h : Decoded .windows p s w past i off fd d u) :
    ∃ t, Segment (engine .windows p env) p.ret u (backPlan p .windowsX86) t ∧
      Cursor .windows p s w (extended past i off fd (.received d)) i (off+d.size) false t := by
  have uniq : ∀ v, w.sockets[i]? = some v → fd = v :=
    fun v hit => Option.some.inj (h.hit.symm.trans hit)
  have g := e.geometry
  have atPC : u.rip = plus p.entry 171 := h.pc
  let v : Cpu := {u with rip := plus p.entry 42}
  have eqv : ope97affffff u = v := by
    unfold ope97affffff v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (ope97affffff u).rip = true := by
    rw [eqv]
    change canonical (plus p.entry 42) = true
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 42) (w := 1)
      (by change _ ≤ (image .receive .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 171 5 .none] v := by
    have ev : observe u ⟨.jmp (.rel (-134)), 5⟩ = ⟨plus p.entry 171,5,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := u) e h.broad 171 5 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-134)), 5⟩ (by rfl) atPC h.live ?_) ev
    rw [ope97affffff_eq u h.live valid,eqv]
    exact .nil _
  exact ⟨v,jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩,
    fun _ x hit => h.handle.trans (uniq x hit)⟩⟩

theorem next_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s) (fd : Word)
    (h : LoopState .windows p s w past i off 176 u) :
    ∃ t, Segment (engine .windows p env) p.ret u (failedPlan p .windowsX86) t ∧
      Cursor .windows p s w (extended past i off fd .error) (i+1) off true t := by
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  have g := e.geometry
  let t1 := op49ffc4 u
  have pc0 : u.rip = plus p.entry 176 := h.pc
  have ev0 : observe u ⟨.un .inc .q (.reg .r12), 3⟩ = ⟨plus p.entry 176,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 179 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 176 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 176 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49ffc4_eq u h.live]
    exact .nil _
  have atPC : t1.rip = plus p.entry 179 := loc
  let v : Cpu := {t1 with rip := plus p.entry 23}
  have eqv : ope95fffffff t1 = v := by
    unfold ope95fffffff v
    rw [atPC]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (ope95fffffff t1).rip = true := by
    rw [eqv]
    change canonical (plus p.entry 23) = true
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 23) (w := 1)
      (by change _ ≤ (image .receive .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsX86 p 179 5 .none] v := by
    have ev : observe t1 ⟨.jmp (.rel (-161)), 5⟩ = ⟨plus p.entry 179,5,[]⟩ := by simp only [observe,atPC]
    refine congrStep (bodyStep (t := t1) e h.broad 179 5 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-161)), 5⟩ (by rfl) atPC h.live ?_) ev
    rw [ope95fffffff_eq t1 h.live valid,eqv]
    exact .nil _
  have idx : u.regs.r12+1 = BitVec.ofNat 64 (i+1) := by rw [h.index,inc]
  exact ⟨v,run.append jump,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,idx,h.log.failed⟩,by simp⟩⟩


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
