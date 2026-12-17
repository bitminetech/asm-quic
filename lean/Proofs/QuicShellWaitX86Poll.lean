import Proofs.QuicShellWaitX86Grant



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def request (w : Resources) (us : Nat) := Query.ppoll w.sockets (us/1000000) (us%1000000*1000)

theorem pollQuery {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us : Nat}
    (h : Loop .linux p s w us w.sockets.length 163 u) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.setupPlan p .linuxX86) t ∧
      Stable .linux p s t ∧ t.rip = plus p.entry 189 ∧
      Calling .linux p w s t .kernel (request w us) ∧
      ∀ v, Wait.touched .linuxX86 .kernel (args .linux t) v → transient .linux p v := by
  have g := e.geometry
  let t1 := op488d3c24 u
  have pc0 : u.rip = plus p.entry 163 := h.loc
  have ev0 : observe u ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 163,4,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c89e6 t1
  have pc1 : t1.rip = plus p.entry 167 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ = ⟨plus p.entry 167,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d542420 t2
  have pc2 : t2.rip = plus p.entry 170 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 170,5,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4531d2 t3
  have pc3 : t3.rip = plus p.entry 175 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ = ⟨plus p.entry 175,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b808000000 t4
  have pc4 : t4.rip = plus p.entry 178 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 8), 6⟩ = ⟨plus p.entry 178,6,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opb80f010000 t5
  have pc5 : t5.rip = plus p.entry 184 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .rax) (.imm 271), 5⟩ = ⟨plus p.entry 184,5,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 189 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 163 4 .none,cpu .wait .linuxX86 p 167 3 .none,cpu .wait .linuxX86 p 170 5 .none,cpu .wait .linuxX86 p 175 3 .none,cpu .wait .linuxX86 p 178 6 .none,cpu .wait .linuxX86 p 184 5 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 163 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d3c24_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 167 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c89e6_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 170 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d542420_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 175 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4531d2_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 178 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 8), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b808000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 184 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 271), 5⟩ (by rfl) pc5 h.live ?_) ev5
    rw [opb80f010000_eq t5 h.live]
    exact .nil _
  have st : Stable .linux p s t6 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  have ptr : (args .linux t6).a0 = Wait.arrayBase .linuxX86 p := by
    change u.regs.rsp = _
    rw [h.sp];simp [Wait.arrayBase,Wait.arrayOffset,profile,plus]
  have dest : (args .linux t6).a2 = Wait.timeout .linuxX86 p := by
    change u.regs.rsp + 32 = _
    rw [h.sp];rfl
  have count : (args .linux t6).a1 = BitVec.ofNat 64 w.sockets.length := h.count
  have countNat : (args .linux t6).a1.toNat = w.sockets.length := by
    have len := input.permitted.1
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have d1 : Allowed .linux p t6 (array .linux t6 .kernel) := by
    change Allowed .linux p t6 ⟨(args .linux t6).a0,8*(args .linux t6).a1.toNat⟩
    rw [ptr,countNat];exact allowedRows e st input.permitted.1
  have d2 : Allowed .linux p t6 (interval .linux t6) := by
    change Allowed .linux p t6 ⟨(args .linux t6).a2,16⟩
    rw [dest]
    exact allowedStack e st 32 16 (by decide) (by decide)
  have ready : Ready .linux p t6 .kernel (request w us) := by
    refine ⟨h.live,h.df,alignedFrame g,(show _ ∧ _ from ⟨?_,h.sp⟩),(fun he => False.elim (by cases he)),
      allowedPair d1 d2,rfl,rfl,rfl,ptr,count,dest,rfl,rfl,?_,?_,?_⟩
    · change t6.rip+2 = plus p.entry 191
      rw [loc];simp [plus,BitVec.add_assoc]
    · change t6.mem.readSize .q (args .linux t6).a2 = _
      rw [dest];exact (show Timeout p us u.mem from h.timed).1
    · change t6.mem.readSize .q ((args .linux t6).a2+8) = _
      rw [dest];exact (show Timeout p us u.mem from h.timed).2
    · rw [ptr];exact fun i hi => h.rows i hi hi
  refine ⟨t6,run,st,loc,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,
    h.fs,h.gs,h.csr⟩,?_⟩
  exact fun v hit => hit.elim (d1.2 v) (d2.2 v)

end Quic.ShellTime.X86_64.WaitProof
