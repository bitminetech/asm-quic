import Proofs.QuicDerSigPutARM64Prologue
import Proofs.QuicDerSigPutARM64Integer

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_add contains_address region slice callReturn)
open Quic.Put24.Contract (Load)

structure FirstCall (os : OS) (l a : Load os.profile) (s u t : State) : Prop where
  prologue : Executes l.actualEntry (nestedEntry l) (startTrace (key (os := os) l s)) s u
  loaded : Quic.DerIntPut.ARM64.Loaded os a u
  sameKey : Quic.DerIntPut.ARM64.key (os := os) a u =
    integerKey os.profile (key (os := os) l s) false 28
  calleeRun : (Quic.DerIntPut.ARM64.registered os).run a u
    (Quic.DerIntPut.traceArm (integerKey os.profile (key (os := os) l s) false 28)) t
  calleeMachine : Executes l.actualEntry (nestedEntry l)
    (Quic.DerIntPut.traceArm (integerKey os.profile (key (os := os) l s) false 28)) u t
  live : t.status = .Running
  prologueStack : SavedStack ((key (os := os) l s).stackBase os.profile)
    (key (os := os) l s).src (key (os := os) l s).dst (key (os := os) l s).written s u.mem
  prologueMem :
    MemFrame ((key (os := os) l s).stackWritable os.profile).Contains s.mem u.mem
  calleeMem :
    let q := integerKey os.profile (key (os := os) l s) false 28
    MemFrame (fun a => (region q.dst 35).Contains a ∨ (region q.written 8).Contains a) u.mem t.mem
  calleeFrame : Quic.DerIntPut.ARM64.Frame u t

theorem firstCall {os : OS} {l a b : Load os.profile} {s : State}
    (entry : Loaded os l s) (linked : Linked l a b) :
    ∃ t, FirstCall os l a s (prologueState s) t := by
  let p := key (os := os) l s
  let u := prologueState s
  let q := integerKey os.profile p false 28
  obtain ⟨run, live, pc, sp, lr, x0, x1, x2, mem⟩ := stackPrologue entry
  have integerImage : Quic.DerIntPut.ARM64.HasImage (nestedEntry l) u.mem := by
    apply mem.integer entry.integerImage
    intro i hi owned
    have h : (p.stack os.profile).Disjoint
        (region p.integerEntry (Quic.DerIntPut.imageExtent os.profile)) :=
      entry.geometry.privateWritable _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have extent : Quic.DerIntPut.imageExtent os.profile = 120 := by cases os <;> rfl
    have valid := entry.geometry.codeValid.2.1
    rw [extent] at valid h
    exact h _ (stackWritableInside owned) (contains_address valid hi)
  have readSource (a : Address) (ha : p.source.Contains a) : u.mem.read8 a = s.mem.read8 a :=
    mem.outside a (fun owned => (geometryValueSources entry.geometry).2.2
      a (stackWritableInside owned) ha)
  have actualPC : a.actualEntry = u.pc := linked.firstEntry.trans pc.symm
  have args : u.readReg64 .x0 = q.src ∧ u.readReg64 .x1 = q.dst ∧ u.readReg64 .x2 = q.written ∧
      u.sp = q.stack ∧ u.readReg64 .lr = q.returnPC := by
    have zeroOffset : p.src = q.src := by
      change p.src = address p.src 0
      rw [Quic.DerIntPut.address_zero]
    refine ⟨x0.trans zeroOffset, x1, ?_, ?_, lr⟩
    · cases os <;> exact x2
    · cases os <;> exact sp
  have ⟨loaded, k⟩ := nestedLoad entry linked false actualPC live integerImage mem.perm
    (fun p => mem.readable p 1) readSource args
  obtain ⟨t, callee, exec, live', frame, memory⟩ := invokeInteger loaded l.actualEntry
  rw [k] at callee exec memory
  change Executes l.actualEntry a.actualEntry (Quic.DerIntPut.traceArm q) u t at exec
  rw [linked.firstEntry] at exec
  exact ⟨t, run, loaded, k, callee, exec, live', savedPrologue entry, mem, memory, frame⟩

end Quic.DerSigPut.ARM64
