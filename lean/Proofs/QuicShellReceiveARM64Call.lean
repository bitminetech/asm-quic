import Proofs.QuicShellReceiveARM64Entry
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

variable {d : Datagram}

theorem call_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : PreparedCall .linux p s w past i off fd d u) :
    ∃ t, Segment (engine .linux p env) p.ret u (decodePlan p .linuxArm) t ∧
      Entered .linux p s w past i off fd d t := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 196 := h.pc
  have atChild : u.pc+(-1012) = (image .receive .linuxArm).adapter+p.slide := by
    have entry : p.entry = (image .receive .linuxArm).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .receive .linuxArm).entry+p.slide)+BitVec.ofNat 64 196+(-1012) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : u.pc+4 = plus p.entry (adapterRet .linuxArm) := by
    change _ = plus p.entry 200
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff03 u
  obtain ⟨old,pending⟩ := h.pending
  have pc0 : u.pc = plus p.entry 196 := loc
  have ev0 : observe u (.bl (-1012)) = ⟨plus p.entry 196,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have edge : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 196 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨49,by decide⟩
      (.bl (-1012)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op97ffff03_eq _ u]
    exact .nil _
  refine ⟨v,edge,h.broad,h.stored,h.live,h.sp,atChild,cont,?_,h.ctx,h.list,h.index,
    h.handle,h.hit,h.data,⟨old,(model .linux).reader u,pending,⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩⟩,h.x18,h.vec,h.tp⟩
  exact (congr (congrArg ShellAddress.Buffers.mk h.input) h.output)


theorem call_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : PreparedCall .macos p s w past i off fd d u) :
    ∃ t, Segment (engine .macos p env) p.ret u (decodePlan p .macosArm) t ∧
      Entered .macos p s w past i off fd d t := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 188 := h.pc
  have atChild : u.pc+(-1052) = (image .receive .macosArm).adapter+p.slide := by
    have entry : p.entry = (image .receive .macosArm).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .receive .macosArm).entry+p.slide)+BitVec.ofNat 64 188+(-1052) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : u.pc+4 = plus p.entry (adapterRet .macosArm) := by
    change _ = plus p.entry 192
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97fffef9 u
  obtain ⟨old,pending⟩ := h.pending
  have pc0 : u.pc = plus p.entry 188 := loc
  have ev0 : observe u (.bl (-1052)) = ⟨plus p.entry 188,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have edge : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 188 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨47,by decide⟩
      (.bl (-1052)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op97fffef9_eq _ u]
    exact .nil _
  refine ⟨v,edge,h.broad,h.stored,h.live,h.sp,atChild,cont,?_,h.ctx,h.list,h.index,
    h.handle,h.hit,h.data,⟨old,(model .macos).reader u,pending,⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩⟩,h.x18,h.vec,h.tp⟩
  exact (congr (congrArg ShellAddress.Buffers.mk h.input) h.output)


theorem call_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : PreparedCall .windows p s w past i off fd d u) :
    ∃ t, Segment (engine .windows p env) p.ret u (decodePlan p .windowsArm) t ∧
      Entered .windows p s w past i off fd d t := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 196 := h.pc
  have atChild : u.pc+(-1156) = (image .receive .windowsArm).adapter+p.slide := by
    have entry : p.entry = (image .receive .windowsArm).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .receive .windowsArm).entry+p.slide)+BitVec.ofNat 64 196+(-1156) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : u.pc+4 = plus p.entry (adapterRet .windowsArm) := by
    change _ = plus p.entry 200
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97fffedf u
  obtain ⟨old,pending⟩ := h.pending
  have pc0 : u.pc = plus p.entry 196 := loc
  have ev0 : observe u (.bl (-1156)) = ⟨plus p.entry 196,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have edge : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 196 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨49,by decide⟩
      (.bl (-1156)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op97fffedf_eq _ u]
    exact .nil _
  refine ⟨v,edge,h.broad,h.stored,h.live,h.sp,atChild,cont,?_,h.ctx,h.list,h.index,
    h.handle,h.hit,h.data,⟨old,(model .windows).reader u,pending,⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩⟩,h.x18,h.vec,h.tp⟩
  exact (congr (congrArg ShellAddress.Buffers.mk h.input) h.output)


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
