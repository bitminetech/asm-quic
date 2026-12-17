import Proofs.QuicShellReceiveRISCV64Restore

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
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {statusCode : Word} {k : Nat}


def epiloguePlan (p : Key) : List Action :=
  [restoreEvent p 0,restoreEvent p 1,restoreEvent p 2,restoreEvent p 3,restoreEvent p 4,restoreEvent p 5,restoreEvent p 6,restoreEvent p 7,restoreEvent p 8,restoreEvent p 9,restoreEvent p 10,restoreEvent p 11,restoreEvent p 12] ++ returnTrace p

theorem epilogue (e : Loaded c l p s) (atEnd : At c p s t 13 180)
    (status : t.regs.get? .x10 = some statusCode) :
    ∃ u, Segment (engine c p env) p.ret t (epiloguePlan p) u ∧ Saved c p s u 13 ∧
      u.regs.get? .PC = some p.ret ∧ ABI s u ∧ u.regs.get? .x10 = some statusCode ∧ u.mem = t.mem := by
  have f0 : Restoring c p s t t statusCode 0 := ⟨atEnd,by simp,status,rfl⟩
  obtain ⟨s1,t0,f1⟩ := restoreTrace (k := 0) e f0 (by decide) (by decide)
    (r 1) 0 (.C_LDSP (0,r 1))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode50 _ (zca e f0.stable)))
    rfl rfl .x1 (known0 e) (fun u => Quic.ShellInit.RISCV64.write1 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s2,t1,f2⟩ := restoreTrace (k := 1) e f1 (by decide) (by decide)
    (r 8) 8 (.C_LDSP (1,r 8))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode52 _ (zca e f1.stable)))
    rfl rfl .x8 (known1 e) (fun u => Quic.ShellInit.RISCV64.write8 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s3,t2,f3⟩ := restoreTrace (k := 2) e f2 (by decide) (by decide)
    (r 9) 16 (.C_LDSP (2,r 9))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode54 _ (zca e f2.stable)))
    rfl rfl .x9 (known2 e) (fun u => Quic.ShellInit.RISCV64.write9 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s4,t3,f4⟩ := restoreTrace (k := 3) e f3 (by decide) (by decide)
    (r 18) 24 (.C_LDSP (3,r 18))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode56 _ (zca e f3.stable)))
    rfl rfl .x18 (known3 e) (fun u => Quic.ShellInit.RISCV64.write18 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s5,t4,f5⟩ := restoreTrace (k := 4) e f4 (by decide) (by decide)
    (r 19) 32 (.C_LDSP (4,r 19))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode58 _ (zca e f4.stable)))
    rfl rfl .x19 (known4 e) (fun u => Quic.ShellInit.RISCV64.write19 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s6,t5,f6⟩ := restoreTrace (k := 5) e f5 (by decide) (by decide)
    (r 20) 40 (.C_LDSP (5,r 20))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode60 _ (zca e f5.stable)))
    rfl rfl .x20 (known5 e) (fun u => Quic.ShellInit.RISCV64.write20 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s7,t6,f7⟩ := restoreTrace (k := 6) e f6 (by decide) (by decide)
    (r 21) 48 (.C_LDSP (6,r 21))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode62 _ (zca e f6.stable)))
    rfl rfl .x21 (known6 e) (fun u => Quic.ShellInit.RISCV64.write21 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s8,t7,f8⟩ := restoreTrace (k := 7) e f7 (by decide) (by decide)
    (r 22) 56 (.C_LDSP (7,r 22))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode64 _ (zca e f7.stable)))
    rfl rfl .x22 (known7 e) (fun u => Quic.ShellInit.RISCV64.write22 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s9,t8,f9⟩ := restoreTrace (k := 8) e f8 (by decide) (by decide)
    (r 23) 64 (.C_LDSP (8,r 23))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode66 _ (zca e f8.stable)))
    rfl rfl .x23 (known8 e) (fun u => Quic.ShellInit.RISCV64.write23 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s10,t9,f10⟩ := restoreTrace (k := 9) e f9 (by decide) (by decide)
    (r 24) 72 (.C_LDSP (9,r 24))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode68 _ (zca e f9.stable)))
    rfl rfl .x24 (known9 e) (fun u => Quic.ShellInit.RISCV64.write24 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s11,t10,f11⟩ := restoreTrace (k := 10) e f10 (by decide) (by decide)
    (r 25) 80 (.C_LDSP (10,r 25))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode70 _ (zca e f10.stable)))
    rfl rfl .x25 (known10 e) (fun u => Quic.ShellInit.RISCV64.write25 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s12,t11,f12⟩ := restoreTrace (k := 11) e f11 (by decide) (by decide)
    (r 26) 88 (.C_LDSP (11,r 26))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode72 _ (zca e f11.stable)))
    rfl rfl .x26 (known11 e) (fun u => Quic.ShellInit.RISCV64.write26 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s13,t12,f13⟩ := restoreTrace (k := 12) e f12 (by decide) (by decide)
    (r 27) 96 (.C_LDSP (12,r 27))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode74 _ (zca e f12.stable)))
    rfl rfl .x27 (known12 e) (fun u => Quic.ShellInit.RISCV64.write27 u _)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨u,t13,done⟩ := release e f13
  exact ⟨u,t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (t11.append (t12.append (t13))))))))))))),done⟩

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
