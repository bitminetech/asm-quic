import Proofs.QuicShellBindRISCV64Args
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

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word}

theorem prime_only_linux (e : Loaded c l p s)
    (h : Positioned c p s u 120 r d) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 120 2 .none,cpu .bind .linuxRV p 122 2 (.frame .write 152 4)] t ∧
      Positioned c p s t 124 r d ∧
      intAt c t (optPtr .linuxRV p) = 1 := by
  have safe : Scratch 152 := ⟨by decide,by decide⟩
  let v := update p u 120 2 .x5 1
  let tmp := stage p v 122 2
  let t := put (storeInt c tmp 152 1) .PC (plus p.entry 124)
  obtain ⟨first,hv⟩ := step120 (env := env) e h.toAt
  have value : v.regs.get? .x5 = some 1 := updateHit _ _ _ _ _ _ (by decide)
  obtain ⟨write,after⟩ := step122 (env := env) e hv value
  have keep (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (n : q ≠ .x5) :
      t.regs.get? q = u.regs.get? q :=
    (read_put_other _ .PC _ _ x).trans ((read_put_other _ .nextPC _ _ y).trans
      (updateOther _ _ _ _ _ _ _ x n y))
  have same (x : Address) (hx : ¬ c.frame.Contains x) :
      t.mem[x.toNat]? = u.mem[x.toNat]? :=
    intOutside tmp c x.toNat (off := 152) (v := 1) (fun j hj eq =>
      hx ((BitVec.eq_of_toNat_eq eq).symm ▸ scratchByte e safe hj))
  refine ⟨t,first.append write,⟨after,⟨(keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.input,
    (keep _ (by decide) (by decide) (by decide)).trans h.output,
    (fun f eq => (keep _ (by decide) (by decide) (by decide)).trans (h.handle f eq)),
    Draft.stack e h.draft same⟩⟩,?_⟩
  exact intValue e safe tmp 1

theorem prime_recv_linux (e : Loaded c l p s)
    (h : Positioned c p s u 146 r d) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 146 4 .none,cpu .bind .linuxRV p 150 2 (.frame .write 152 4)] t ∧
      Positioned c p s t 152 r d ∧
      intAt c t (optPtr .linuxRV p) = 4194304 := by
  have safe : Scratch 152 := ⟨by decide,by decide⟩
  let v := update p u 146 4 .x5 4194304
  let tmp := stage p v 150 2
  let t := put (storeInt c tmp 152 4194304) .PC (plus p.entry 152)
  obtain ⟨first,hv⟩ := step146 (env := env) e h.toAt
  have value : v.regs.get? .x5 = some 4194304 := updateHit _ _ _ _ _ _ (by decide)
  obtain ⟨write,after⟩ := step150 (env := env) e hv value
  have keep (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (n : q ≠ .x5) :
      t.regs.get? q = u.regs.get? q :=
    (read_put_other _ .PC _ _ x).trans ((read_put_other _ .nextPC _ _ y).trans
      (updateOther _ _ _ _ _ _ _ x n y))
  have same (x : Address) (hx : ¬ c.frame.Contains x) :
      t.mem[x.toNat]? = u.mem[x.toNat]? :=
    intOutside tmp c x.toNat (off := 152) (v := 4194304) (fun j hj eq =>
      hx ((BitVec.eq_of_toNat_eq eq).symm ▸ scratchByte e safe hj))
  refine ⟨t,first.append write,⟨after,⟨(keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.input,
    (keep _ (by decide) (by decide) (by decide)).trans h.output,
    (fun f eq => (keep _ (by decide) (by decide) (by decide)).trans (h.handle f eq)),
    Draft.stack e h.draft same⟩⟩,?_⟩
  exact intValue e safe tmp 4194304

theorem prime_name_linux (e : Loaded c l p s)
    (h : Positioned c p s u 220 r d) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 220 4 .none,cpu .bind .linuxRV p 224 2 (.frame .write 144 4)] t ∧
      Positioned c p s t 226 r d ∧
      intAt c t (lenPtr .linuxRV p) = 32 := by
  have safe : Scratch 144 := ⟨by decide,by decide⟩
  let v := update p u 220 4 .x5 32
  let tmp := stage p v 224 2
  let t := put (storeInt c tmp 144 32) .PC (plus p.entry 226)
  obtain ⟨first,hv⟩ := step220 (env := env) e h.toAt
  have value : v.regs.get? .x5 = some 32 := updateHit _ _ _ _ _ _ (by decide)
  obtain ⟨write,after⟩ := step224 (env := env) e hv value
  have keep (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (n : q ≠ .x5) :
      t.regs.get? q = u.regs.get? q :=
    (read_put_other _ .PC _ _ x).trans ((read_put_other _ .nextPC _ _ y).trans
      (updateOther _ _ _ _ _ _ _ x n y))
  have same (x : Address) (hx : ¬ c.frame.Contains x) :
      t.mem[x.toNat]? = u.mem[x.toNat]? :=
    intOutside tmp c x.toNat (off := 144) (v := 32) (fun j hj eq =>
      hx ((BitVec.eq_of_toNat_eq eq).symm ▸ scratchByte e safe hj))
  refine ⟨t,first.append write,⟨after,⟨(keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.input,
    (keep _ (by decide) (by decide) (by decide)).trans h.output,
    (fun f eq => (keep _ (by decide) (by decide) (by decide)).trans (h.handle f eq)),
    Draft.stack e h.draft same⟩⟩,?_⟩
  exact intValue e safe tmp 32


end Quic.ShellUDP.Bind.RISCV64.BindProof
