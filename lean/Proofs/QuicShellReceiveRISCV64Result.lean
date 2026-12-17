import Proofs.QuicShellReceiveRISCV64Status
import Proofs.QuicShellReceiveJournal

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

structure Payload (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (loc : Nat) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off loc t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.get? .x20 = some fd
  ptr : t.regs.get? .x21 = some (plus p.list off)
  room : off+2112 ≤ p.extent
  result : outcome c p off fd (.received d) t

theorem failed_linux (e : Loaded c l p s)
    (h : Responded c p s w past i off fd .error u) :
    ∃ t, Segment (engine c p env) p.ret u (resultPlan p .linuxRV ++ failedPlan p .linuxRV) t ∧
      Cursor c p s w (extended past i off fd .error) (i+1) off true t := by
  obtain ⟨v,reg,answer⟩ := h.result
  let a := update p u 118 2 .x31 (-4096)
  let b := update p a 120 2 .x31 (-4095)
  obtain ⟨r1,f1⟩ := step118 (env := env) e h.toAt
  obtain ⟨r2,f2⟩ := step120 (env := env) e f1 (updateHit p u 118 2 .x31 (-4096) (by decide))
  have keep (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (z : q ≠ .x31) :
      b.regs.get? q = u.regs.get? q :=
    (updateOther p a 120 2 .x31 q (-4095) x z y).trans (updateOther p u 118 2 .x31 q (-4096) x z y)
  have val := (keep .x10 (by decide) (by decide) (by decide)).trans reg
  have limit := updateHit p a 120 2 .x31 (-4095) (by decide)
  have test : zopz0zKzJ_u v (-4095) = true := by
    change 2^64-4095 ≤ v.toNat at answer
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  obtain ⟨edge,f⟩ := take122 (env := env) e f2 _ val _ limit test
  have kept (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (z : q ≠ .x31) :=
    (branchOther p b 122 4 174 true q x y).trans (keep q x y z)
  have loc : LoopState c p s w past i off 174 (branch p b 122 4 174 true) :=
    ⟨f,(kept _ (by decide) (by decide) (by decide)).trans h.ctx,
      (kept _ (by decide) (by decide) (by decide)).trans h.list,
      (kept _ (by decide) (by decide) (by decide)).trans h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_linux (env := env) e fd loc
  exact ⟨t,((r1.append r2).append edge).append tail,atLoop⟩

theorem payload_linux (e : Loaded c l p s) {d : Datagram}
    (h : Responded c p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine c p env) p.ret u (resultPlan p .linuxRV) t ∧
      Payload c p s w past i off fd d 126 t := by
  obtain ⟨v,reg,answer⟩ := h.result
  let a := update p u 118 2 .x31 (-4096)
  let b := update p a 120 2 .x31 (-4095)
  obtain ⟨r1,f1⟩ := step118 (env := env) e h.toAt
  obtain ⟨r2,f2⟩ := step120 (env := env) e f1 (updateHit p u 118 2 .x31 (-4096) (by decide))
  have keep (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (z : q ≠ .x31) :
      b.regs.get? q = u.regs.get? q :=
    (updateOther p a 120 2 .x31 q (-4095) x z y).trans (updateOther p u 118 2 .x31 q (-4096) x z y)
  have val := (keep .x10 (by decide) (by decide) (by decide)).trans reg
  have limit := updateHit p a 120 2 .x31 (-4095) (by decide)
  have test : zopz0zKzJ_u v (-4095) = false := by
    have ok : v = BitVec.ofNat 64 d.payload.length := answer.1
    have := d.fits
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt,ok]
    omega
  obtain ⟨edge,f⟩ := skip122 (env := env) e f2 _ val _ limit test
  have kept (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) (z : q ≠ .x31) :=
    (branchOther p b 122 4 126 false q x y).trans (keep q x y z)
  have loc : LoopState c p s w past i off 126 (branch p b 122 4 126 false) :=
    ⟨f,(kept _ (by decide) (by decide) (by decide)).trans h.ctx,
      (kept _ (by decide) (by decide) (by decide)).trans h.list,
      (kept _ (by decide) (by decide) (by decide)).trans h.index,h.log⟩
  exact ⟨_,((r1.append r2).append edge),⟨loc,h.hit,(kept _ (by decide) (by decide) (by decide)).trans h.handle,
    (kept _ (by decide) (by decide) (by decide)).trans h.ptr,h.room,
    ⟨v,(kept _ (by decide) (by decide) (by decide)).trans reg,answer⟩⟩⟩


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
