import Proofs.QuicShellBindRISCV64Scratch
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

theorem step120 (e : Loaded c l p s) (f : At c p s t 13 120) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 120 2 .none]
      (update p t 120 2 .x5 1) ∧
    At c p s (update p t 120 2 .x5 1) 13 122 := by
  refine regStep e f (by decide) (by decide) (decoded120 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 120 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 1 (r 0) (r 5) 0 zero (write5 u 1)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 120 (by decide)]
    rfl

theorem step124 (e : Loaded c l p s) (f : At c p s t 13 124)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 124 2 .none]
      (update p t 124 2 .x10 x) ∧
    At c p s (update p t 124 2 .x10 x) 13 126 := by
  refine regStep e f (by decide) (by decide) (decoded124 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 124 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 20) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 124 (by decide)]
    rfl

theorem step126 (e : Loaded c l p s) (f : At c p s t 13 126) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 126 4 .none]
      (update p t 126 4 .x11 41) ∧
    At c p s (update p t 126 4 .x11 41) 13 130 := by
  refine regStep e f (by decide) (by decide) (decoded126 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 126 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 41 (r 0) (r 11) 0 zero (write11 u 41)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 126 (by decide)]
    rfl

theorem step130 (e : Loaded c l p s) (f : At c p s t 13 130) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 130 2 .none]
      (update p t 130 2 .x12 26) ∧
    At c p s (update p t 130 2 .x12 26) 13 132 := by
  refine regStep e f (by decide) (by decide) (decoded130 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 130 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 26 (r 0) (r 12) 0 zero (write12 u 26)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 130 (by decide)]
    rfl

theorem step132 (e : Loaded c l p s) (f : At c p s t 13 132)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 132 2 .none]
      (update p t 132 2 .x13 (x+152)) ∧
    At c p s (update p t 132 2 .x13 (x+152)) 13 134 := by
  refine regStep e f (by decide) (by decide) (decoded132 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 132 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 152 (r 2) (r 13) x rx (write13 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 132 (by decide)]
    rfl

theorem step134 (e : Loaded c l p s) (f : At c p s t 13 134) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 134 2 .none]
      (update p t 134 2 .x14 4) ∧
    At c p s (update p t 134 2 .x14 4) 13 136 := by
  refine regStep e f (by decide) (by decide) (decoded134 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 134 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 4 (r 0) (r 14) 0 zero (write14 u 4)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 134 (by decide)]
    rfl

theorem step136 (e : Loaded c l p s) (f : At c p s t 13 136) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 136 4 .none]
      (update p t 136 4 .x17 208) ∧
    At c p s (update p t 136 4 .x17 208) 13 140 := by
  refine regStep e f (by decide) (by decide) (decoded136 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 136 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 208 (r 0) (r 17) 0 zero (write17 u 208)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 136 (by decide)]
    rfl

theorem step146 (e : Loaded c l p s) (f : At c p s t 13 146) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 146 4 .none]
      (update p t 146 4 .x5 4194304) ∧
    At c p s (update p t 146 4 .x5 4194304) 13 150 := by
  refine regStep e f (by decide) (by decide) (decoded146 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 146 4
    change (execute_UTYPE 1024 (r 5) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write5]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 146 (by decide)]
    rfl

theorem step152 (e : Loaded c l p s) (f : At c p s t 13 152)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 152 2 .none]
      (update p t 152 2 .x10 x) ∧
    At c p s (update p t 152 2 .x10 x) 13 154 := by
  refine regStep e f (by decide) (by decide) (decoded152 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 152 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 20) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 152 (by decide)]
    rfl

theorem step154 (e : Loaded c l p s) (f : At c p s t 13 154) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 154 2 .none]
      (update p t 154 2 .x11 1) ∧
    At c p s (update p t 154 2 .x11 1) 13 156 := by
  refine regStep e f (by decide) (by decide) (decoded154 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 154 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 1 (r 0) (r 11) 0 zero (write11 u 1)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 154 (by decide)]
    rfl

theorem step156 (e : Loaded c l p s) (f : At c p s t 13 156) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 156 2 .none]
      (update p t 156 2 .x12 8) ∧
    At c p s (update p t 156 2 .x12 8) 13 158 := by
  refine regStep e f (by decide) (by decide) (decoded156 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 156 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 8 (r 0) (r 12) 0 zero (write12 u 8)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 156 (by decide)]
    rfl

theorem step158 (e : Loaded c l p s) (f : At c p s t 13 158)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 158 2 .none]
      (update p t 158 2 .x13 (x+152)) ∧
    At c p s (update p t 158 2 .x13 (x+152)) 13 160 := by
  refine regStep e f (by decide) (by decide) (decoded158 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 158 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 152 (r 2) (r 13) x rx (write13 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 158 (by decide)]
    rfl

theorem step160 (e : Loaded c l p s) (f : At c p s t 13 160) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 160 2 .none]
      (update p t 160 2 .x14 4) ∧
    At c p s (update p t 160 2 .x14 4) 13 162 := by
  refine regStep e f (by decide) (by decide) (decoded160 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 160 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 4 (r 0) (r 14) 0 zero (write14 u 4)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 160 (by decide)]
    rfl

theorem step162 (e : Loaded c l p s) (f : At c p s t 13 162) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 162 4 .none]
      (update p t 162 4 .x17 208) ∧
    At c p s (update p t 162 4 .x17 208) 13 166 := by
  refine regStep e f (by decide) (by decide) (decoded162 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 162 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 208 (r 0) (r 17) 0 zero (write17 u 208)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 162 (by decide)]
    rfl

theorem step170 (e : Loaded c l p s) (f : At c p s t 13 170)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 170 2 .none]
      (update p t 170 2 .x10 x) ∧
    At c p s (update p t 170 2 .x10 x) 13 172 := by
  refine regStep e f (by decide) (by decide) (decoded170 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 170 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 20) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 170 (by decide)]
    rfl

theorem step172 (e : Loaded c l p s) (f : At c p s t 13 172) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 172 2 .none]
      (update p t 172 2 .x11 1) ∧
    At c p s (update p t 172 2 .x11 1) 13 174 := by
  refine regStep e f (by decide) (by decide) (decoded172 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 172 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 1 (r 0) (r 11) 0 zero (write11 u 1)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 172 (by decide)]
    rfl

theorem step174 (e : Loaded c l p s) (f : At c p s t 13 174) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 174 2 .none]
      (update p t 174 2 .x12 7) ∧
    At c p s (update p t 174 2 .x12 7) 13 176 := by
  refine regStep e f (by decide) (by decide) (decoded174 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 174 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 7 (r 0) (r 12) 0 zero (write12 u 7)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 174 (by decide)]
    rfl

theorem step176 (e : Loaded c l p s) (f : At c p s t 13 176)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 176 2 .none]
      (update p t 176 2 .x13 (x+152)) ∧
    At c p s (update p t 176 2 .x13 (x+152)) 13 178 := by
  refine regStep e f (by decide) (by decide) (decoded176 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 176 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 152 (r 2) (r 13) x rx (write13 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 176 (by decide)]
    rfl

theorem step178 (e : Loaded c l p s) (f : At c p s t 13 178) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 178 2 .none]
      (update p t 178 2 .x14 4) ∧
    At c p s (update p t 178 2 .x14 4) 13 180 := by
  refine regStep e f (by decide) (by decide) (decoded178 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 178 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 4 (r 0) (r 14) 0 zero (write14 u 4)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 178 (by decide)]
    rfl

theorem step180 (e : Loaded c l p s) (f : At c p s t 13 180) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 180 4 .none]
      (update p t 180 4 .x17 208) ∧
    At c p s (update p t 180 4 .x17 208) 13 184 := by
  refine regStep e f (by decide) (by decide) (decoded180 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 180 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 208 (r 0) (r 17) 0 zero (write17 u 208)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 180 (by decide)]
    rfl

theorem step188 (e : Loaded c l p s) (f : At c p s t 13 188)
    (x : Word) (hx : t.regs.get? .x18 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 188 2 .none]
      (update p t 188 2 .x10 x) ∧
    At c p s (update p t 188 2 .x10 x) 13 190 := by
  refine regStep e f (by decide) (by decide) (decoded188 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 188 2
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 18) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 188 (by decide)]
    rfl

theorem step190 (e : Loaded c l p s) (f : At c p s t 13 190)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 190 2 .none]
      (update p t 190 2 .x11 (x+112)) ∧
    At c p s (update p t 190 2 .x11 (x+112)) 13 192 := by
  refine regStep e f (by decide) (by decide) (decoded190 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 190 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 190 (by decide)]
    rfl

theorem step192 (e : Loaded c l p s) (f : At c p s t 13 192)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 192 2 .none]
      (update p t 192 2 .x12 (x+144)) ∧
    At c p s (update p t 192 2 .x12 (x+144)) 13 194 := by
  refine regStep e f (by decide) (by decide) (decoded192 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 192 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 144 (r 2) (r 12) x rx (write12 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 192 (by decide)]
    rfl

theorem step200 (e : Loaded c l p s) (f : At c p s t 13 200)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 200 2 .none]
      (update p t 200 2 .x10 x) ∧
    At c p s (update p t 200 2 .x10 x) 13 202 := by
  refine regStep e f (by decide) (by decide) (decoded200 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 200 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 20) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 200 (by decide)]
    rfl

theorem step202 (e : Loaded c l p s) (f : At c p s t 13 202)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 202 2 .none]
      (update p t 202 2 .x11 (x+112)) ∧
    At c p s (update p t 202 2 .x11 (x+112)) 13 204 := by
  refine regStep e f (by decide) (by decide) (decoded202 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 202 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 202 (by decide)]
    rfl

theorem step204 (e : Loaded c l p s) (f : At c p s t 13 204) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 204 4 .none]
      (update p t 204 4 .x17 200) ∧
    At c p s (update p t 204 4 .x17 200) 13 208 := by
  refine regStep e f (by decide) (by decide) (decoded204 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 204 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 200 (r 0) (r 17) 0 zero (write17 u 200)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 204 (by decide)]
    rfl

theorem step220 (e : Loaded c l p s) (f : At c p s t 13 220) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 220 4 .none]
      (update p t 220 4 .x5 32) ∧
    At c p s (update p t 220 4 .x5 32) 13 224 := by
  refine regStep e f (by decide) (by decide) (decoded220 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 220 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 32 (r 0) (r 5) 0 zero (write5 u 32)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 220 (by decide)]
    rfl

theorem step226 (e : Loaded c l p s) (f : At c p s t 13 226)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 226 2 .none]
      (update p t 226 2 .x10 x) ∧
    At c p s (update p t 226 2 .x10 x) 13 228 := by
  refine regStep e f (by decide) (by decide) (decoded226 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 226 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 20) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 226 (by decide)]
    rfl

theorem step228 (e : Loaded c l p s) (f : At c p s t 13 228)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 228 2 .none]
      (update p t 228 2 .x11 (x+112)) ∧
    At c p s (update p t 228 2 .x11 (x+112)) 13 230 := by
  refine regStep e f (by decide) (by decide) (decoded228 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 228 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 228 (by decide)]
    rfl

theorem step230 (e : Loaded c l p s) (f : At c p s t 13 230)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 230 2 .none]
      (update p t 230 2 .x12 (x+144)) ∧
    At c p s (update p t 230 2 .x12 (x+144)) 13 232 := by
  refine regStep e f (by decide) (by decide) (decoded230 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 230 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 144 (r 2) (r 12) x rx (write12 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 230 (by decide)]
    rfl

theorem step232 (e : Loaded c l p s) (f : At c p s t 13 232) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 232 4 .none]
      (update p t 232 4 .x17 204) ∧
    At c p s (update p t 232 4 .x17 204) 13 236 := by
  refine regStep e f (by decide) (by decide) (decoded232 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 232 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 204 (r 0) (r 17) 0 zero (write17 u 204)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 232 (by decide)]
    rfl

theorem step252 (e : Loaded c l p s) (f : At c p s t 13 252) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 252 4 .none]
      (update p t 252 4 .x6 40) ∧
    At c p s (update p t 252 4 .x6 40) 13 256 := by
  refine regStep e f (by decide) (by decide) (decoded252 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 252 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 40 (r 0) (r 6) 0 zero (write6 u 40)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 252 (by decide)]
    rfl

theorem step262 (e : Loaded c l p s) (f : At c p s t 13 262)
    (x : Word) (hx : t.regs.get? .x21 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 262 2 .none]
      (update p t 262 2 .x21 (x+16)) ∧
    At c p s (update p t 262 2 .x21 (x+16)) 13 264 := by
  refine regStep e f (by decide) (by decide) (decoded262 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 262 2
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans hx)
    exact add_immediate 16 (r 21) (r 21) x rx (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 262 (by decide)]
    rfl

theorem step268 (e : Loaded c l p s) (f : At c p s t 13 268)
    (x : Word) (hx : t.regs.get? .x21 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 268 4 .none]
      (update p t 268 4 .x11 (x+8)) ∧
    At c p s (update p t 268 4 .x11 (x+8)) 13 272 := by
  refine regStep e f (by decide) (by decide) (decoded268 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 268 4
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans hx)
    exact add_immediate 8 (r 21) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 268 (by decide)]
    rfl

theorem step272 (e : Loaded c l p s) (f : At c p s t 13 272)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 272 2 .none]
      (update p t 272 2 .x10 (x+112)) ∧
    At c p s (update p t 272 2 .x10 (x+112)) 13 274 := by
  refine regStep e f (by decide) (by decide) (decoded272 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 272 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 10) x rx (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 272 (by decide)]
    rfl

theorem step286 (e : Loaded c l p s) (f : At c p s t 13 286)
    (x : Word) (hx : t.regs.get? .x5 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 286 2 .none]
      (update p t 286 2 .x5 (x+1)) ∧
    At c p s (update p t 286 2 .x5 (x+1)) 13 288 := by
  refine regStep e f (by decide) (by decide) (decoded286 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 286 2
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    exact add_immediate 1 (r 5) (r 5) x rx (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 286 (by decide)]
    rfl

theorem step292 (e : Loaded c l p s) (f : At c p s t 13 292)
    (x : Word) (hx : t.regs.get? .x19 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 292 4 .none]
      (update p t 292 4 .x11 (x+8)) ∧
    At c p s (update p t 292 4 .x11 (x+8)) 13 296 := by
  refine regStep e f (by decide) (by decide) (decoded292 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 292 4
    have rx := read19 u x ((read_put_other _ .nextPC .x19 _ (by decide)).trans hx)
    exact add_immediate 8 (r 19) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 292 (by decide)]
    rfl

theorem step296 (e : Loaded c l p s) (f : At c p s t 13 296)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 296 2 .none]
      (update p t 296 2 .x10 (x+112)) ∧
    At c p s (update p t 296 2 .x10 (x+112)) 13 298 := by
  refine regStep e f (by decide) (by decide) (decoded296 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 296 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 10) x rx (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 296 (by decide)]
    rfl


end Quic.ShellUDP.Bind.RISCV64.BindProof
