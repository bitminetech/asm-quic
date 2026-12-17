import Proofs.QuicShellReceiveX86Entry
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

variable {d : Datagram}

theorem slotSafe (g : Geometry .receive (profile os) p) (x : Word) (hit : returnCell os p x) :
    transient os p x := by
  obtain ⟨inside,lo⟩ := retBelow g hit
  exact ⟨inside,by omega⟩

theorem sourceSafe (g : Geometry .receive (profile os) p) {j : Nat} (hj : j < 32) :
    ¬ returnCell os p (plus (buffers (profile os) p off).input j) := by
  intro hit
  have low := (retBelow g hit).2
  have start := sourceNat g off
  have room := sourceRoom g off
  have upper := Nat.le_trans room.2 g.stackValid
  have bad := (withinSelf (Nat.le_trans room.2 g.stackValid) (x := plus (buffers (profile os) p off).input j)
    ⟨j,by omega,rfl⟩).1
  change (buffers (profile os) p off).input.toNat ≤ _ at bad
  omega

theorem call_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : PreparedCall .linux p s w past i off fd d u) :
    ∃ t, Segment (engine .linux p env) p.ret u (decodePlan p .linuxX86) t ∧
      Entered .linux p s w past i off fd d t := by
  have g := e.geometry
  have loc : u.rip = plus p.entry 159 := h.pc
  have atChild : u.rip+5+(-852) = (image .receive .linuxX86).adapter+p.slide := by
    have entry : p.entry = (image .receive .linuxX86).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .receive .linuxX86).entry+p.slide)+BitVec.ofNat 64 159+5+(-852) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : u.rip+5 = plus p.entry (adapterRet .linuxX86) := by
    change _ = plus p.entry 164
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope8acfcffff u
  obtain ⟨old,pending⟩ := h.pending
  have sp : u.regs.rsp = p.frame .receive .linuxX86 := h.sp
  have canon : canonical (u.rip+5+(-852)) = true := by
    rw [atChild]
    apply e.adapterCanonical
    exact withinSelf e.child.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .linux p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .linux p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have pc0 : u.rip = plus p.entry 159 := loc
  have ev0 : observe u ⟨.call (.rel (-852)), 5⟩ = ⟨plus p.entry 159,5,Operand.data .receive .linuxX86 p .pushReturn⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 159 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 159 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-852)), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope8acfcffff_eq u h.live canon]
    exact .nil _
  refine ⟨v,edge,wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,?_,h.ctx,h.list,h.index,
    h.handle,h.hit,?_,⟨old,(model .linux).reader u,pending,?_⟩,h.df,h.fs,h.gs,h.csr⟩
  · exact (Quic.DerIntGet.X86_64.readWordWrite u.mem (u.regs.rsp-8) (u.rip+5)).trans cont
  · exact (congr (congrArg ShellAddress.Buffers.mk h.input) h.output)
  · exact h.data.keep (fun j hj => written _ (sourceSafe g hj))
  · apply exterior _ written
    intro k hk _ hit
    have part : p.part.Contains (plus p.list k) := by
      change p.list.toNat ≤ _ ∧ _ < p.list.toNat + p.extent
      rw [cursorNat g (by omega)];omega
    exact (g.listApart _ part).1 (.inl (retBelow g hit).1)


theorem call_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : PreparedCall .macos p s w past i off fd d u) :
    ∃ t, Segment (engine .macos p env) p.ret u (decodePlan p .macosX86) t ∧
      Entered .macos p s w past i off fd d t := by
  have g := e.geometry
  have loc : u.rip = plus p.entry 153 := h.pc
  have atChild : u.rip+5+(-926) = (image .receive .macosX86).adapter+p.slide := by
    have entry : p.entry = (image .receive .macosX86).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .receive .macosX86).entry+p.slide)+BitVec.ofNat 64 153+5+(-926) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : u.rip+5 = plus p.entry (adapterRet .macosX86) := by
    change _ = plus p.entry 158
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope862fcffff u
  obtain ⟨old,pending⟩ := h.pending
  have sp : u.regs.rsp = p.frame .receive .macosX86 := h.sp
  have canon : canonical (u.rip+5+(-926)) = true := by
    rw [atChild]
    apply e.adapterCanonical
    exact withinSelf e.child.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .macos p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have pc0 : u.rip = plus p.entry 153 := loc
  have ev0 : observe u ⟨.call (.rel (-926)), 5⟩ = ⟨plus p.entry 153,5,Operand.data .receive .macosX86 p .pushReturn⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 153 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 153 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-926)), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope862fcffff_eq u h.live canon]
    exact .nil _
  refine ⟨v,edge,wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,?_,h.ctx,h.list,h.index,
    h.handle,h.hit,?_,⟨old,(model .macos).reader u,pending,?_⟩,h.df,h.fs,h.gs,h.csr⟩
  · exact (Quic.DerIntGet.X86_64.readWordWrite u.mem (u.regs.rsp-8) (u.rip+5)).trans cont
  · exact (congr (congrArg ShellAddress.Buffers.mk h.input) h.output)
  · exact h.data.keep (fun j hj => written _ (sourceSafe g hj))
  · apply exterior _ written
    intro k hk _ hit
    have part : p.part.Contains (plus p.list k) := by
      change p.list.toNat ≤ _ ∧ _ < p.list.toNat + p.extent
      rw [cursorNat g (by omega)];omega
    exact (g.listApart _ part).1 (.inl (retBelow g hit).1)


theorem call_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : PreparedCall .windows p s w past i off fd d u) :
    ∃ t, Segment (engine .windows p env) p.ret u (decodePlan p .windowsX86) t ∧
      Entered .windows p s w past i off fd d t := by
  have g := e.geometry
  have loc : u.rip = plus p.entry 166 := h.pc
  have atChild : u.rip+5+(-1019) = (image .receive .windowsX86).adapter+p.slide := by
    have entry : p.entry = (image .receive .windowsX86).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .receive .windowsX86).entry+p.slide)+BitVec.ofNat 64 166+5+(-1019) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : u.rip+5 = plus p.entry (adapterRet .windowsX86) := by
    change _ = plus p.entry 171
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope805fcffff u
  obtain ⟨old,pending⟩ := h.pending
  have sp : u.regs.rsp = p.frame .receive .windowsX86 := h.sp
  have canon : canonical (u.rip+5+(-1019)) = true := by
    rw [atChild]
    apply e.adapterCanonical
    exact withinSelf e.child.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .windows p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have pc0 : u.rip = plus p.entry 166 := loc
  have ev0 : observe u ⟨.call (.rel (-1019)), 5⟩ = ⟨plus p.entry 166,5,Operand.data .receive .windowsX86 p .pushReturn⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 166 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 166 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-1019)), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope805fcffff_eq u h.live canon]
    exact .nil _
  refine ⟨v,edge,wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,?_,h.ctx,h.list,h.index,
    h.handle,h.hit,?_,⟨old,(model .windows).reader u,pending,?_⟩,h.df,h.fs,h.gs,h.csr⟩
  · exact (Quic.DerIntGet.X86_64.readWordWrite u.mem (u.regs.rsp-8) (u.rip+5)).trans cont
  · exact (congr (congrArg ShellAddress.Buffers.mk h.input) h.output)
  · exact h.data.keep (fun j hj => written _ (sourceSafe g hj))
  · apply exterior _ written
    intro k hk _ hit
    have part : p.part.Contains (plus p.list k) := by
      change p.list.toNat ≤ _ ∧ _ < p.list.toNat + p.extent
      rw [cursorNat g (by omega)];omega
    exact (g.listApart _ part).1 (.inl (retBelow g hit).1)


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
