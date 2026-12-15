import Proofs.QuicConnFindODCIDRVBranch

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}

theorem Same.reg {k : Register} {v : RegisterType k} (same : Same s t)
    (pc : k ≠ .PC) (npc : k ≠ .nextPC) (value : s.regs.get? k = some v) :
    t.regs.get? k = some v := (same.2 k pc npc).symm.trans value

theorem step0 (h : Ready e 0 s) {a : Word} (base : s.regs.get? .x14 = some a)
    (g : Grant e a 8) :
    let t := advance l s 0 .x5 (reader.word x.mapping a)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(0,4)] [⟨.read,a,8⟩]) t ∧ Ready e 4 t := by
  refine regStep h (by decide) (ins0 h) ?_ .x5 (reader.word x.mapping a) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read14 base]
    exact congrArg (fun z => [Event.mk .read z 8]) (BitVec.add_zero a)
  · apply load8 (imm := 0) (src := r 14) (dst := r 5) h (read14 (s := stage l s _) ((read_put_other _ .nextPC .x14 _ (by decide)).trans base)) _ g
    · rfl
    · exact BitVec.add_zero a

theorem step4 (h : Ready e 4 s) :
    let t := advance l s 4 .x6 32
    Prefix (l.actualCall+4) s (emit l.actualEntry [(4,4)] []) t ∧ Ready e 8 t := by
  refine regStep h (by decide) (ins4 h) ?_ .x6 32 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl

theorem step12 (h : Ready e 12 s) {a : Word} (base : s.regs.get? .x10 = some a)
    (g : Grant e a 8) :
    let t := advance l s 12 .x14 (reader.word x.mapping a)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(12,4)] [⟨.read,a,8⟩]) t ∧ Ready e 16 t := by
  refine regStep h (by decide) (ins12 h) ?_ .x14 (reader.word x.mapping a) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read10 base]
    exact congrArg (fun z => [Event.mk .read z 8]) (BitVec.add_zero a)
  · apply load8 (imm := 0) (src := r 10) (dst := r 14) h (read10 (s := stage l s _) ((read_put_other _ .nextPC .x10 _ (by decide)).trans base)) _ g
    · rfl
    · exact BitVec.add_zero a

theorem step16 (h : Ready e 16 s) :
    let t := advance l s 16 .x6 20
    Prefix (l.actualCall+4) s (emit l.actualEntry [(16,4)] []) t ∧ Ready e 20 t := by
  refine regStep h (by decide) (ins16 h) ?_ .x6 20 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl

theorem step24 (h : Ready e 24 s) {a : Word} (base : s.regs.get? .x13 = some a)
    (g : Grant e (a + 920) 8) :
    let t := advance l s 24 .x16 (reader.word x.mapping (a + 920))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(24,4)] [⟨.read,(a + 920),8⟩]) t ∧ Ready e 28 t := by
  refine regStep h (by decide) (ins24 h) ?_ .x16 (reader.word x.mapping (a + 920)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read13 base]
    rfl
  · apply load8 (imm := 920) (src := r 13) (dst := r 16) h (read13 (s := stage l s _) ((read_put_other _ .nextPC .x13 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step28 (h : Ready e 28 s) {a : Word} (base : s.regs.get? .x13 = some a)
    (g : Grant e (a + 912) 8) :
    let t := advance l s 28 .x17 (reader.word x.mapping (a + 912))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(28,4)] [⟨.read,(a + 912),8⟩]) t ∧ Ready e 32 t := by
  refine regStep h (by decide) (ins28 h) ?_ .x17 (reader.word x.mapping (a + 912)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read13 base]
    rfl
  · apply load8 (imm := 912) (src := r 13) (dst := r 17) h (read13 (s := stage l s _) ((read_put_other _ .nextPC .x13 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step32 (h : Ready e 32 s) {a b : Word} (left : s.regs.get? .x13 = some a) (right : s.regs.get? .x17 = some b) :
    let t := advance l s 32 .x17 (a + b)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(32,4)] []) t ∧ Ready e 36 t := by
  refine regStep h (by decide) (ins32 h) ?_ .x17 (a + b) (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · have lhs := (read13 (s := stage l s 32) ((read_put_other _ .nextPC .x13 _ (by decide)).trans left))
    have rhs := (read17 (s := stage l s 32) ((read_put_other _ .nextPC .x17 _ (by decide)).trans right))
    change (execute_RTYPE (r 17) (r 13) (r 17) .ADD).run (stage l s 32) = _
    simp only [execute_RTYPE, run_bind, run_pure,lhs,rhs]
    rfl

theorem step36 (h : Ready e 36 s) {a : Word} (base : s.regs.get? .x11 = some a)
    (g : Grant e a 8) :
    let t := advance l s 36 .x11 (reader.word x.mapping a)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(36,4)] [⟨.read,a,8⟩]) t ∧ Ready e 40 t := by
  refine regStep h (by decide) (ins36 h) ?_ .x11 (reader.word x.mapping a) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read11 base]
    exact congrArg (fun z => [Event.mk .read z 8]) (BitVec.add_zero a)
  · apply load8 (imm := 0) (src := r 11) (dst := r 11) h (read11 (s := stage l s _) ((read_put_other _ .nextPC .x11 _ (by decide)).trans base)) _ g
    · rfl
    · exact BitVec.add_zero a

theorem step40 (h : Ready e 40 s) :
    let t := advance l s 40 .x7 4096
    Prefix (l.actualCall+4) s (emit l.actualEntry [(40,4)] []) t ∧ Ready e 44 t := by
  refine regStep h (by decide) (ins40 h) ?_ .x7 4096 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl

theorem step44 (h : Ready e 44 s) {a : Word} (base : s.regs.get? .x7 = some a) :
    let t := advance l s 44 .x7 (a + (2520#12).signExtend 64)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(44,4)] []) t ∧ Ready e 48 t := by
  refine regStep h (by decide) (ins44 h) ?_ .x7 (a + (2520#12).signExtend 64) (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · have src := (read7 (s := stage l s 44) ((read_put_other _ .nextPC .x7 _ (by decide)).trans base))
    change (execute_ITYPE 2520 (r 7) (r 7) .ADDI).run (stage l s 44) = _
    simp only [execute_ITYPE, run_bind, src]
    rfl

theorem step52 (h : Ready e 52 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 4) 4) :
    let t := advance l s 52 .x5 ((BitVec.ofNat 32 (reader.number x.mapping (a + 4) 4)).zeroExtend 64)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(52,4)] [⟨.read,(a + 4),4⟩]) t ∧ Ready e 56 t := by
  refine regStep h (by decide) (ins52 h) ?_ .x5 ((BitVec.ofNat 32 (reader.number x.mapping (a + 4) 4)).zeroExtend 64) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load4 (imm := 4) (src := r 17) (dst := r 5) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step60 (h : Ready e 60 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 16) 8) :
    let t := advance l s 60 .x5 (reader.word x.mapping (a + 16))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(60,4)] [⟨.read,(a + 16),8⟩]) t ∧ Ready e 64 t := by
  refine regStep h (by decide) (ins60 h) ?_ .x5 (reader.word x.mapping (a + 16)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 16) (src := r 17) (dst := r 5) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step68 (h : Ready e 68 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 8) 8) :
    let t := advance l s 68 .x5 (reader.word x.mapping (a + 8))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(68,4)] [⟨.read,(a + 8),8⟩]) t ∧ Ready e 72 t := by
  refine regStep h (by decide) (ins68 h) ?_ .x5 (reader.word x.mapping (a + 8)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 8) (src := r 17) (dst := r 5) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step72 (h : Ready e 72 s) :
    let t := advance l s 72 .x6 1
    Prefix (l.actualCall+4) s (emit l.actualEntry [(72,4)] []) t ∧ Ready e 76 t := by
  refine regStep h (by decide) (ins72 h) ?_ .x6 1 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl

theorem step80 (h : Ready e 80 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 32) 8) :
    let t := advance l s 80 .x5 (reader.word x.mapping (a + 32))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(80,4)] [⟨.read,(a + 32),8⟩]) t ∧ Ready e 84 t := by
  refine regStep h (by decide) (ins80 h) ?_ .x5 (reader.word x.mapping (a + 32)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 32) (src := r 17) (dst := r 5) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step88 (h : Ready e 88 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 232) 8) :
    let t := advance l s 88 .x5 (reader.word x.mapping (a + 232))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(88,4)] [⟨.read,(a + 232),8⟩]) t ∧ Ready e 92 t := by
  refine regStep h (by decide) (ins88 h) ?_ .x5 (reader.word x.mapping (a + 232)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 232) (src := r 17) (dst := r 5) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step96 (h : Ready e 96 s) {a : Word} (base : s.regs.get? .x10 = some a)
    (g : Grant e (a + 8) 8) :
    let t := advance l s 96 .x5 (reader.word x.mapping (a + 8))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(96,4)] [⟨.read,(a + 8),8⟩]) t ∧ Ready e 100 t := by
  refine regStep h (by decide) (ins96 h) ?_ .x5 (reader.word x.mapping (a + 8)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read10 base]
    rfl
  · apply load8 (imm := 8) (src := r 10) (dst := r 5) h (read10 (s := stage l s _) ((read_put_other _ .nextPC .x10 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step100 (h : Ready e 100 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 240) 8) :
    let t := advance l s 100 .x6 (reader.word x.mapping (a + 240))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(100,4)] [⟨.read,(a + 240),8⟩]) t ∧ Ready e 104 t := by
  refine regStep h (by decide) (ins100 h) ?_ .x6 (reader.word x.mapping (a + 240)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 240) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step108 (h : Ready e 108 s) {a : Word} (base : s.regs.get? .x10 = some a)
    (g : Grant e (a + 16) 8) :
    let t := advance l s 108 .x5 (reader.word x.mapping (a + 16))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(108,4)] [⟨.read,(a + 16),8⟩]) t ∧ Ready e 112 t := by
  refine regStep h (by decide) (ins108 h) ?_ .x5 (reader.word x.mapping (a + 16)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read10 base]
    rfl
  · apply load8 (imm := 16) (src := r 10) (dst := r 5) h (read10 (s := stage l s _) ((read_put_other _ .nextPC .x10 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step112 (h : Ready e 112 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 248) 8) :
    let t := advance l s 112 .x6 (reader.word x.mapping (a + 248))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(112,4)] [⟨.read,(a + 248),8⟩]) t ∧ Ready e 116 t := by
  refine regStep h (by decide) (ins112 h) ?_ .x6 (reader.word x.mapping (a + 248)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 248) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step120 (h : Ready e 120 s) {a : Word} (base : s.regs.get? .x10 = some a)
    (g : Grant e (a + 24) 8) :
    let t := advance l s 120 .x5 (reader.word x.mapping (a + 24))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(120,4)] [⟨.read,(a + 24),8⟩]) t ∧ Ready e 124 t := by
  refine regStep h (by decide) (ins120 h) ?_ .x5 (reader.word x.mapping (a + 24)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read10 base]
    rfl
  · apply load8 (imm := 24) (src := r 10) (dst := r 5) h (read10 (s := stage l s _) ((read_put_other _ .nextPC .x10 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step124 (h : Ready e 124 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 256) 8) :
    let t := advance l s 124 .x6 (reader.word x.mapping (a + 256))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(124,4)] [⟨.read,(a + 256),8⟩]) t ∧ Ready e 128 t := by
  refine regStep h (by decide) (ins124 h) ?_ .x6 (reader.word x.mapping (a + 256)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 256) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step132 (h : Ready e 132 s) {a : Word} (base : s.regs.get? .x12 = some a)
    (g : Grant e a 8) :
    let t := advance l s 132 .x5 (reader.word x.mapping a)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(132,4)] [⟨.read,a,8⟩]) t ∧ Ready e 136 t := by
  refine regStep h (by decide) (ins132 h) ?_ .x5 (reader.word x.mapping a) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read12 base]
    exact congrArg (fun z => [Event.mk .read z 8]) (BitVec.add_zero a)
  · apply load8 (imm := 0) (src := r 12) (dst := r 5) h (read12 (s := stage l s _) ((read_put_other _ .nextPC .x12 _ (by decide)).trans base)) _ g
    · rfl
    · exact BitVec.add_zero a

theorem step136 (h : Ready e 136 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 40) 8) :
    let t := advance l s 136 .x6 (reader.word x.mapping (a + 40))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(136,4)] [⟨.read,(a + 40),8⟩]) t ∧ Ready e 140 t := by
  refine regStep h (by decide) (ins136 h) ?_ .x6 (reader.word x.mapping (a + 40)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 40) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step144 (h : Ready e 144 s) {a : Word} (base : s.regs.get? .x12 = some a)
    (g : Grant e (a + 8) 8) :
    let t := advance l s 144 .x5 (reader.word x.mapping (a + 8))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(144,4)] [⟨.read,(a + 8),8⟩]) t ∧ Ready e 148 t := by
  refine regStep h (by decide) (ins144 h) ?_ .x5 (reader.word x.mapping (a + 8)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read12 base]
    rfl
  · apply load8 (imm := 8) (src := r 12) (dst := r 5) h (read12 (s := stage l s _) ((read_put_other _ .nextPC .x12 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step148 (h : Ready e 148 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 48) 8) :
    let t := advance l s 148 .x6 (reader.word x.mapping (a + 48))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(148,4)] [⟨.read,(a + 48),8⟩]) t ∧ Ready e 152 t := by
  refine regStep h (by decide) (ins148 h) ?_ .x6 (reader.word x.mapping (a + 48)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 48) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step156 (h : Ready e 156 s) {a : Word} (base : s.regs.get? .x12 = some a)
    (g : Grant e (a + 16) 8) :
    let t := advance l s 156 .x5 (reader.word x.mapping (a + 16))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(156,4)] [⟨.read,(a + 16),8⟩]) t ∧ Ready e 160 t := by
  refine regStep h (by decide) (ins156 h) ?_ .x5 (reader.word x.mapping (a + 16)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read12 base]
    rfl
  · apply load8 (imm := 16) (src := r 12) (dst := r 5) h (read12 (s := stage l s _) ((read_put_other _ .nextPC .x12 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step160 (h : Ready e 160 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 56) 8) :
    let t := advance l s 160 .x6 (reader.word x.mapping (a + 56))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(160,4)] [⟨.read,(a + 56),8⟩]) t ∧ Ready e 164 t := by
  refine regStep h (by decide) (ins160 h) ?_ .x6 (reader.word x.mapping (a + 56)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 56) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step168 (h : Ready e 168 s) {a : Word} (base : s.regs.get? .x12 = some a)
    (g : Grant e (a + 24) 8) :
    let t := advance l s 168 .x5 (reader.word x.mapping (a + 24))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(168,4)] [⟨.read,(a + 24),8⟩]) t ∧ Ready e 172 t := by
  refine regStep h (by decide) (ins168 h) ?_ .x5 (reader.word x.mapping (a + 24)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read12 base]
    rfl
  · apply load8 (imm := 24) (src := r 12) (dst := r 5) h (read12 (s := stage l s _) ((read_put_other _ .nextPC .x12 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step172 (h : Ready e 172 s) {a : Word} (base : s.regs.get? .x17 = some a)
    (g : Grant e (a + 64) 8) :
    let t := advance l s 172 .x6 (reader.word x.mapping (a + 64))
    Prefix (l.actualCall+4) s (emit l.actualEntry [(172,4)] [⟨.read,(a + 64),8⟩]) t ∧ Ready e 176 t := by
  refine regStep h (by decide) (ins172 h) ?_ .x6 (reader.word x.mapping (a + 64)) (by simp [ScratchRegister]) (by decide) ?_
  · simp only [observe,read17 base]
    rfl
  · apply load8 (imm := 64) (src := r 17) (dst := r 6) h (read17 (s := stage l s _) ((read_put_other _ .nextPC .x17 _ (by decide)).trans base)) _ g
    · rfl
    · rfl

theorem step180 (h : Ready e 180 s) {a b : Word} (left : s.regs.get? .x17 = some a) (right : s.regs.get? .x13 = some b) :
    let t := advance l s 180 .x17 (a - b)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(180,4)] []) t ∧ Ready e 184 t := by
  refine regStep h (by decide) (ins180 h) ?_ .x17 (a - b) (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · have lhs := (read17 (s := stage l s 180) ((read_put_other _ .nextPC .x17 _ (by decide)).trans left))
    have rhs := (read13 (s := stage l s 180) ((read_put_other _ .nextPC .x13 _ (by decide)).trans right))
    change (execute_RTYPE (r 13) (r 17) (r 17) .SUB).run (stage l s 180) = _
    simp only [execute_RTYPE, run_bind, run_pure,lhs,rhs]
    rfl

theorem step188 (h : Ready e 188 s) {a b : Word} (left : s.regs.get? .x17 = some a) (right : s.regs.get? .x7 = some b) :
    let t := advance l s 188 .x17 (a + b)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(188,4)] []) t ∧ Ready e 192 t := by
  refine regStep h (by decide) (ins188 h) ?_ .x17 (a + b) (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · have lhs := (read17 (s := stage l s 188) ((read_put_other _ .nextPC .x17 _ (by decide)).trans left))
    have rhs := (read7 (s := stage l s 188) ((read_put_other _ .nextPC .x7 _ (by decide)).trans right))
    change (execute_RTYPE (r 7) (r 17) (r 17) .ADD).run (stage l s 188) = _
    simp only [execute_RTYPE, run_bind, run_pure,lhs,rhs]
    rfl

theorem step192 (h : Ready e 192 s) {a : Word} (base : s.regs.get? .x16 = some a) :
    let t := advance l s 192 .x16 (a + (4095#12).signExtend 64)
    Prefix (l.actualCall+4) s (emit l.actualEntry [(192,4)] []) t ∧ Ready e 196 t := by
  refine regStep h (by decide) (ins192 h) ?_ .x16 (a + (4095#12).signExtend 64) (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · have src := (read16 (s := stage l s 192) ((read_put_other _ .nextPC .x16 _ (by decide)).trans base))
    change (execute_ITYPE 4095 (r 16) (r 16) .ADDI).run (stage l s 192) = _
    simp only [execute_ITYPE, run_bind, src]
    rfl

theorem step200 (h : Ready e 200 s) :
    let t := advance l s 200 .x10 1
    Prefix (l.actualCall+4) s (emit l.actualEntry [(200,4)] []) t ∧ Ready e 204 t := by
  refine regStep h (by decide) (ins200 h) ?_ .x10 1 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl

theorem step208 (h : Ready e 208 s) :
    let t := advance l s 208 .x17 0
    Prefix (l.actualCall+4) s (emit l.actualEntry [(208,4)] []) t ∧ Ready e 212 t := by
  refine regStep h (by decide) (ins208 h) ?_ .x17 0 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl

theorem step216 (h : Ready e 216 s) :
    let t := advance l s 216 .x10 0
    Prefix (l.actualCall+4) s (emit l.actualEntry [(216,4)] []) t ∧ Ready e 220 t := by
  refine regStep h (by decide) (ins216 h) ?_ .x10 0 (by simp [ScratchRegister]) (by decide) ?_
  · rfl
  · rfl


end Quic.ConnFindODCID.RISCV64
