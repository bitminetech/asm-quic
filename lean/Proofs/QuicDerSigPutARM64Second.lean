import Proofs.QuicDerSigPutARM64Middle

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_add address_nat contains_address region slice callReturn)
open Quic.Put24.Contract (Load)

def CallWritable (os : OS) (p : Public) (a : Address) : Prop :=
  p.destination.Contains a ∨ (p.stackWritable os.profile).Contains a

theorem widenCall {os : OS} {p : Public} {size : Nat} {m t : Memory}
    (geo : Geometry os.profile p size) (bound : p.r.bytes ≤ 35) (second : Bool) (ret : Nat)
    (frame : let q := integerKey os.profile p second ret
      MemFrame (fun a => (region q.dst 35).Contains a ∨ (region q.written 8).Contains a) m t) :
    MemFrame (CallWritable os p) m t := by
  obtain ⟨_, dst⟩ := integerDestinationFits geo bound second ret
  obtain ⟨_, count⟩ := integerCountFits geo second ret
  exact frame.weaken (fun a h => h.elim (fun hd => .inl (dst a hd)) (fun hw => .inr (count a hw)))

structure SecondCall (os : OS) (l b : Load os.profile) (s t v z : State) : Prop where
  middle : Executes l.actualEntry (nestedEntry l)
    (middleTrace l.actualEntry ((key (os := os) l s).stackBase os.profile)) t v
  loaded : Quic.DerIntPut.ARM64.Loaded os b v
  sameKey : Quic.DerIntPut.ARM64.key (os := os) b v =
    integerKey os.profile (key (os := os) l s) true 60
  calleeRun : (Quic.DerIntPut.ARM64.registered os).run b v
    (Quic.DerIntPut.traceArm (integerKey os.profile (key (os := os) l s) true 60)) z
  calleeMachine : Executes l.actualEntry (nestedEntry l)
    (Quic.DerIntPut.traceArm (integerKey os.profile (key (os := os) l s) true 60)) v z
  live : z.status = .Running
  middleMem : v.mem = t.mem
  calleeMem :
    let q := integerKey os.profile (key (os := os) l s) true 60
    MemFrame (fun a => (region q.dst 35).Contains a ∨ (region q.written 8).Contains a) v.mem z.mem
  calleeFrame : Quic.DerIntPut.ARM64.Frame v z

theorem secondCall {os : OS} {l a b : Load os.profile} {s u t : State}
    (entry : Loaded os l s) (linked : Linked l a b) (first : FirstCall os l a s u t) :
    ∃ z, SecondCall os l b s t (middleState t) z := by
  let p := key (os := os) l s
  let frame := p.stackBase os.profile
  let v := middleState t
  let q := integerKey os.profile p true 60
  have bound : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  have oldMem : MemFrame (CallWritable os p) s.mem t.mem :=
    (first.prologueMem.weaken (fun _ h => Or.inr h)).trans
      (widenCall entry.geometry bound false 28 first.calleeMem)
  have wrapperSeparate (i : Nat) (hi : i < imageARM64.length) :
      ¬ CallWritable os p (address l.actualEntry i) := by
    have here := contains_address entry.geometry.codeValid.1 hi
    have protect := entry.geometry.privateWritable
    intro inWrite
    rcases inWrite with dst | stack
    · exact protect p.destination List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
        _ dst here
    · exact protect (p.stack os.profile)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (stackWritableInside stack) here
  have image := oldMem.image entry.image wrapperSeparate
  have saved := firstSaved entry first
  have count := firstCount entry first
  have sp : t.sp = frame := by
    have spEq := congrArg State.sp first.calleeFrame.2
    have init : u.sp = (Quic.DerIntPut.ARM64.key (os := os) a u).stack := rfl
    rw [first.sameKey] at init
    exact spEq.trans (init.trans (by cases os <;> rfl))
  have aligned : t.spAligned = true := by
    have al := first.loaded.stackAligned
    have spEq := congrArg State.sp first.calleeFrame.2
    change t.sp = u.sp at spEq
    have mask : t.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change t.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod, spEq]
      exact al
    simp [State.spAligned, mask]
  have rd (i : Nat) (hi : i < 8) : t.mem.canRead (address t.sp (8*i)) 8 = true := by
    rw [sp]
    exact oldMem.readable _ _ (entry.stackWordRead i hi)
  have pc : t.pc = address l.actualEntry 28 := by
    have site := linked.firstCall
    have ret : callReturn a = address l.actualEntry 28 := by
      rw [callReturn, site]
      change address (address l.actualEntry (nestedSite os.profile false)) os.profile.callLength = _
      rw [address_add, callOffset]
      rfl
    exact first.calleeRun.2.1.trans ret
  have distance : nestedEntry l = l.actualEntry - 128 := by cases os <;> rfl
  obtain ⟨mid, live, memory, vsp, vpc, lr, src, dst, cnt⟩ :=
    middleSegment distance pc first.live image aligned (rd 2 (by decide)) (rd 3 (by decide)) (rd 5 (by decide))
  change v.mem = t.mem at memory
  rw [sp] at mid
  have mem : MemFrame (CallWritable os p) s.mem v.mem := by rw [memory]; exact oldMem
  have integerImage : Quic.DerIntPut.ARM64.HasImage (nestedEntry l) v.mem := by
    apply mem.integer entry.integerImage
    intro i hi owned
    have extent : Quic.DerIntPut.imageExtent os.profile = 120 := by cases os <;> rfl
    have codeValid := entry.geometry.codeValid.2.1
    rw [extent] at codeValid
    have here := contains_address codeValid hi
    have inList : region p.integerEntry (Quic.DerIntPut.imageExtent os.profile) ∈
        [p.source, region p.entry imageARM64.length,
          region p.integerEntry (Quic.DerIntPut.imageExtent os.profile),
          region p.returnPC (Quic.DerIntPut.returnWidth os.profile)] :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases owned with dst | stack
    · have apart := entry.geometry.privateWritable p.destination List.mem_cons_self _ inList
      rw [extent] at apart
      exact apart _ dst here
    · have apart := entry.geometry.privateWritable (p.stack os.profile)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ inList
      rw [extent] at apart
      exact apart _ (stackWritableInside stack) here
  have readSource (a : Address) (ha : p.source.Contains a) : v.mem.read8 a = s.mem.read8 a := by
    apply mem.outside a
    intro owns
    exact owns.elim (fun h => (geometryValueSources entry.geometry).1 a h ha)
      (fun h => (geometryValueSources entry.geometry).2.2 a (stackWritableInside h) ha)
  have actualPC : b.actualEntry = v.pc := linked.secondEntry.trans vpc.symm
  have args : v.readReg64 .x0 = q.src ∧ v.readReg64 .x1 = q.dst ∧ v.readReg64 .x2 = q.written ∧
      v.sp = q.stack ∧ v.readReg64 .lr = q.returnPC := by
    refine ⟨?_, ?_, ?_, ?_, lr⟩
    · change v.readReg64 .x0 = _
      exact src.trans (by rw [sp]; change t.mem.read64 (address frame 16) + 32 = _; rw [saved.source]; rfl)
    · refine dst.trans ?_
      rw [sp]
      change t.mem.read64 (address frame 24) + 2 + t.mem.read64 (address frame 40) = _
      rw [saved.destination, count]
      unfold q integerKey address
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · refine cnt.trans ?_
      rw [sp]
      cases os <;> rfl
    · exact vsp.trans (sp.trans (by cases os <;> rfl))
  have ⟨loaded, k⟩ := nestedLoad entry linked true actualPC live integerImage mem.perm
    (fun p => mem.readable p 1) readSource args
  obtain ⟨z, callee, exec, calleeLive, frameEq, memoryEq⟩ := invokeInteger loaded l.actualEntry
  rw [k] at callee exec memoryEq
  change Executes l.actualEntry b.actualEntry (Quic.DerIntPut.traceArm q) v z at exec
  rw [linked.secondEntry] at exec
  exact ⟨z, mid, loaded, k, callee, exec, calleeLive, memory, memoryEq, frameEq⟩

end Quic.DerSigPut.ARM64
