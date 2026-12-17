import Proofs.QuicShellBindRISCV64Full
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

def emit (c : Layout) (p : Key) (t : RAMMachine) (loc j : Nat) (value : Word) :=
  put (patchWord (stage p t loc 4) (plus (c.physical p.list) j) value) .PC (plus p.entry (loc+4))

theorem emitOther (c : Layout) (p : Key) (t : RAMMachine) (loc j : Nat) (v : Word)
    (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) :
    (emit c p t loc j v).regs.get? q = t.regs.get? q := by
  rw [emit,read_put_other _ _ _ _ x,wordRegs]
  exact read_put_other _ _ _ _ y

theorem slotByte (e : Loaded c l p s) (hn : n < 5) (hi : i < 8) :
    (c.report p).Contains (plus (plus (c.physical p.list) (8 * n)) i) :=
  offset_in e.native.eventsValid (inside_offset e.native.eventsValid (d := 8 * n) (w := 8)
    (by change 8 * n+8 ≤ 40;omega) (by decide)) hi

structure Filling (c : Layout) (p : Key) (s t : RAMMachine) (k : Nat) : Prop where
  context : ∀ x, (c.context p).Contains x → t.mem[x.toNat]? = s.mem[x.toNat]?
  slots : ∀ j < k, word t (plus (c.physical p.list) (8 * j)) = if j < 2 then -1 else 0

theorem Filling.push (e : Loaded c l p s) (h : Filling c p s t n)
    (hn : n < 5) (loc : Nat) (v : Word) (value : v = if n < 2 then -1 else 0) :
    Filling c p s (emit c p t loc (8 * n) v) (n+1) := by
  let u := stage p t loc 4
  let m := patchWord u (plus (c.physical p.list) (8 * n)) v
  constructor
  · intro x hit
    change m.mem[x.toNat]? = _
    unfold m
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.context x hit
    intro j hj eq
    exact e.contextReport x hit ((BitVec.eq_of_toNat_eq eq).symm ▸ slotByte e hn hj)
  intro j hj
  by_cases same : j = n
  · subst j;exact (wordWrite u _ v).trans value
  refine Eq.trans (wordCongr (t := m) (s := t) ?_) (h.slots j (by omega))
  intro a ha
  unfold m
  rw [patchWord_outside _ _ _ _ ?_]
  · rfl
  intro b hb eq
  have bad := BitVec.eq_of_toNat_eq eq
  unfold plus at bad
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at bad
  have neq := congrArg (fun v : Address => (v-c.physical p.list).toNat) bad
  simp only [BitVec.add_comm (c.physical p.list),BitVec.add_sub_cancel,BitVec.toNat_ofNat] at neq
  omega

theorem Saved.report (e : Loaded c l p s) (h : Saved c p s t 13)
    (hn : n < 5) (v : Word) :
    Saved c p s (patchWord t (plus (c.physical p.list) (8 * n)) v) 13 := by
  refine ⟨h.stable.write _ _ (fun j hj => e.native.writable _ (slotByte e hn hj)),?_,?_⟩
  · intro i hi j hj
    by_cases bound : i < 13
    · rw [patchWord_outside _ _ _ _ ?_]
      · exact h.saved i hi j hj
      intro b hb eq
      exact e.native.apart _ ((BitVec.eq_of_toNat_eq eq).symm ▸ slotByte e hn hb)
        (stackByte e i bound j hj)
    · omega
  · intro x away
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.frame x away
    intro j hj eq
    exact away (.inr (.inl ((BitVec.eq_of_toNat_eq eq).symm ▸ slotByte e hn hj)))

theorem emitTrace (e : Loaded c l p s) {loc : Nat} (f : At c p s t 13 loc)
    (site : loc ∈ offsets) (cpu : loc ∉ traps .bind) (hn : n < 5)
    (imm : BitVec 12) (src base : regidx) (val ptr : Word)
    (dec : DecodedAt c p t loc 4 (.STORE (imm,src,base,8)))
    (address : ptr + sign_extend (m := 64) imm = plus p.list (8 * n))
    (pointer : (rX_bits base).run (stage p t loc 4) = .ok ptr (stage p t loc 4))
    (value : (rX_bits src).run (stage p t loc 4) = .ok val (stage p t loc 4))
    (obs : observe .bind p t = some ⟨plus p.entry loc,4,[(.write,plus p.list (8 * n),8)]⟩) :
    Segment (engine c p env) p.ret t [Quic.ShellUDP.Bind.cpu .bind .linuxRV p loc 4 (.store (8 * n) 8)]
      (emit c p t loc (8 * n) val) ∧ At c p s (emit c p t loc (8 * n) val) 13 (loc+4) := by
  let u := stage p t loc 4
  let v := patchWord u (plus (c.physical p.list) (8 * n)) val
  have fu := f.toSaved.nextPC loc 4
  have fv : Saved c p s v 13 := Saved.report e fu hn val
  have fit : 8 * n+8 ≤ 40 := by omega
  have grant := e.partWrite u fu.stable (8 * n) fit (by omega)
  have aligned : (plus p.list (8 * n)).toNat % 8 = 0 := by
    have eq := Quic.HeapAlloc.Registered.offset_nat e.geometry.part
      (d := 8 * n) (w := 8) fit (by decide)
    change (plus p.list (8 * n)).toNat = p.list.toNat + 8 * n at eq
    rw [eq]
    have := e.geometry.listAlign
    omega
  have effect : (executeSite (.STORE (imm,src,base,8))).run u = .ok (.Retire_Success ()) v :=
    run_store_word src imm grant aligned base pointer address value
  have npc : v.regs.get? .nextPC = some (plus p.entry (loc+4)) := by
    unfold v;rw [wordRegs];exact read_put _ _ _
  exact ⟨cpuStep e site f.pc cpu obs (retireAt e f.stable f.pc site dec effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,
    (emitOther c p t loc (8 * n) val .x2 (by decide) (by decide)).trans f.sp⟩

theorem step46 (e : Loaded c l p s) (f : At c p s t 13 46) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 46 2 .none]
      (update p t 46 2 .x5 (-1)) ∧
    At c p s (update p t 46 2 .x5 (-1)) 13 48 := by
  refine regStep e f (by decide) (by decide) (decoded46 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 46 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate (-1) (r 0) (r 5) 0 zero (write5 u (-1))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl

theorem step48 (e : Loaded c l p s) (f : At c p s t 13 48)
    (src : t.regs.get? .x19 = some p.list) (value : t.regs.get? .x5 = some (-1)) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 48 4 (.store 0 8)]
      (emit c p t 48 0 (-1)) ∧ At c p s (emit c p t 48 0 (-1)) 13 52 := by
  refine emitTrace (n := 0) e f (by decide) (by decide) (by decide) 0 (r 5) (r 19) (-1) p.list
    (decoded48 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    (read5 _ _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans value)) ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 48 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 48,4,[(.write,x+0,8)]⟩ : Event)) = _
  rw [src];rfl

theorem step52 (e : Loaded c l p s) (f : At c p s t 13 52)
    (src : t.regs.get? .x19 = some p.list) (value : t.regs.get? .x5 = some (-1)) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 52 4 (.store 8 8)]
      (emit c p t 52 8 (-1)) ∧ At c p s (emit c p t 52 8 (-1)) 13 56 := by
  refine emitTrace (n := 1) e f (by decide) (by decide) (by decide) 8 (r 5) (r 19) (-1) p.list
    (decoded52 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    (read5 _ _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans value)) ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 52 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 52,4,[(.write,x+8,8)]⟩ : Event)) = _
  rw [src];rfl

theorem step56 (e : Loaded c l p s) (f : At c p s t 13 56)
    (src : t.regs.get? .x19 = some p.list) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 56 4 (.store 16 8)]
      (emit c p t 56 16 0) ∧ At c p s (emit c p t 56 16 0) 13 60 := by
  refine emitTrace (n := 2) e f (by decide) (by decide) (by decide) 16 (r 0) (r 19) 0 p.list
    (decoded56 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    rfl ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 56 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 56,4,[(.write,x+16,8)]⟩ : Event)) = _
  rw [src];rfl

theorem step60 (e : Loaded c l p s) (f : At c p s t 13 60)
    (src : t.regs.get? .x19 = some p.list) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 60 4 (.store 24 8)]
      (emit c p t 60 24 0) ∧ At c p s (emit c p t 60 24 0) 13 64 := by
  refine emitTrace (n := 3) e f (by decide) (by decide) (by decide) 24 (r 0) (r 19) 0 p.list
    (decoded60 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    rfl ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 60 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 60,4,[(.write,x+24,8)]⟩ : Event)) = _
  rw [src];rfl

theorem step64 (e : Loaded c l p s) (f : At c p s t 13 64)
    (src : t.regs.get? .x19 = some p.list) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 64 4 (.store 32 8)]
      (emit c p t 64 32 0) ∧ At c p s (emit c p t 64 32 0) 13 68 := by
  refine emitTrace (n := 4) e f (by decide) (by decide) (by decide) 32 (r 0) (r 19) 0 p.list
    (decoded64 e f) rfl (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans src))
    rfl ?_
  simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 64 (by decide)]
  change (do let x ← t.regs.get? .x19
             pure (⟨plus p.entry 64,4,[(.write,x+32,8)]⟩ : Event)) = _
  rw [src];rfl

structure Cleared (c : Layout) (p : Key) (s t : RAMMachine) (loc : Nat) : Prop
    extends At c p s t 13 loc where
  ctx : t.regs.get? .x9 = some p.arg
  input : t.regs.get? .x18 = some p.input
  output : t.regs.get? .x19 = some p.list
  filled : Filling c p s t 5

theorem clear_linux (e : Loaded c l p s) (h : Begun c p s u 46) :
    ∃ t, Segment (engine c p env) p.ret u (initializePlan p .linuxRV) t ∧
      Cleared c p s t 68 := by
  let t0 := update p u 46 2 .x5 (-1)
  obtain ⟨start,f0⟩ := step46 (env := env) e h.toAt
  have a0 : Filling c p s t0 0 :=
    ⟨fun x hx => h.untouched x (e.contextFrame x hx),fun _ h => by omega⟩
  have val0 : t0.regs.get? .x5 = some (-1) := updateHit _ _ _ _ _ _ (by decide)
  have ctx0 := (updateOther p u 46 2 .x5 .x9 (-1) (by decide) (by decide) (by decide)).trans h.ctx
  have input0 := (updateOther p u 46 2 .x5 .x18 (-1) (by decide) (by decide) (by decide)).trans h.input
  have output0 := (updateOther p u 46 2 .x5 .x19 (-1) (by decide) (by decide) (by decide)).trans h.output
  let t1 := emit c p t0 48 0 (-1)
  obtain ⟨run0,f1⟩ := step48 (env := env) e f0 output0 val0
  have a1 : Filling c p s t1 1 := a0.push e (by decide) 48 (-1) (by decide)
  have ctx1 := (emitOther c p t0 48 0 (-1) .x9 (by decide) (by decide)).trans ctx0
  have input1 := (emitOther c p t0 48 0 (-1) .x18 (by decide) (by decide)).trans input0
  have output1 := (emitOther c p t0 48 0 (-1) .x19 (by decide) (by decide)).trans output0
  have val1 := (emitOther c p t0 48 0 (-1) .x5 (by decide) (by decide)).trans val0
  let t2 := emit c p t1 52 8 (-1)
  obtain ⟨run1,f2⟩ := step52 (env := env) e f1 output1 val1
  have a2 : Filling c p s t2 2 := a1.push e (by decide) 52 (-1) (by decide)
  have ctx2 := (emitOther c p t1 52 8 (-1) .x9 (by decide) (by decide)).trans ctx1
  have input2 := (emitOther c p t1 52 8 (-1) .x18 (by decide) (by decide)).trans input1
  have output2 := (emitOther c p t1 52 8 (-1) .x19 (by decide) (by decide)).trans output1
  let t3 := emit c p t2 56 16 0
  obtain ⟨run2,f3⟩ := step56 (env := env) e f2 output2
  have a3 : Filling c p s t3 3 := a2.push e (by decide) 56 0 (by decide)
  have ctx3 := (emitOther c p t2 56 16 0 .x9 (by decide) (by decide)).trans ctx2
  have input3 := (emitOther c p t2 56 16 0 .x18 (by decide) (by decide)).trans input2
  have output3 := (emitOther c p t2 56 16 0 .x19 (by decide) (by decide)).trans output2
  let t4 := emit c p t3 60 24 0
  obtain ⟨run3,f4⟩ := step60 (env := env) e f3 output3
  have a4 : Filling c p s t4 4 := a3.push e (by decide) 60 0 (by decide)
  have ctx4 := (emitOther c p t3 60 24 0 .x9 (by decide) (by decide)).trans ctx3
  have input4 := (emitOther c p t3 60 24 0 .x18 (by decide) (by decide)).trans input3
  have output4 := (emitOther c p t3 60 24 0 .x19 (by decide) (by decide)).trans output3
  let t5 := emit c p t4 64 32 0
  obtain ⟨run4,f5⟩ := step64 (env := env) e f4 output4
  have a5 : Filling c p s t5 5 := a4.push e (by decide) 64 0 (by decide)
  have ctx5 := (emitOther c p t4 64 32 0 .x9 (by decide) (by decide)).trans ctx4
  have input5 := (emitOther c p t4 64 32 0 .x18 (by decide) (by decide)).trans input4
  have output5 := (emitOther c p t4 64 32 0 .x19 (by decide) (by decide)).trans output4
  exact ⟨t5,start.append (run0.append (run1.append (run2.append (run3.append run4)))),
    f5,ctx5,input5,output5,a5⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
