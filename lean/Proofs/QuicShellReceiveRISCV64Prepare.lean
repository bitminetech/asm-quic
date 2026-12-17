import Proofs.QuicShellReceiveRISCV64Args
import Proofs.QuicShellReceiveRegions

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

structure Prepared (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (q : Query) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off 114 t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.get? .x20 = some fd
  ptr : t.regs.get? .x21 = some (plus p.list off)
  room : off+2112 ≤ p.extent
  ready : Ready c p t .kernel q

theorem prepare_linux (e : Loaded c l p s)
    (h : Space c p s w past i off fd t)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ v, Segment (engine c p env) p.ret t (preparePlan p .linuxRV) v ∧
      Prepared c p s w past i off fd (.recvfrom k off (ShellReceive.request .linux fd)) v := by
  obtain ⟨u,pre,f⟩ := initializeLength (env := env) e h
  let frame := p.frame .receive .linuxRV
  let start := plus p.list off
  let v34 := update p u 92 2 .x10 fd
  obtain ⟨run34,f34⟩ := step92 (env := env) e f.toAt fd f.handle
  let v35 := update p v34 94 4 .x11 (start+64)
  obtain ⟨run35,f35⟩ := step94 (env := env) e f34 start ((updateOther p u 92 2 .x10 .x21 fd (by decide) (by decide) (by decide)).trans f.ptr)
  let v36 := update p v35 98 2 .x12 1
  obtain ⟨run36,f36⟩ := step98 (env := env) e f35
  let v37 := update p v36 100 2 .x12 2048
  obtain ⟨run37,f37⟩ := step100 (env := env) e f36 (updateHit p v35 98 2 .x12 1 (by decide))
  let v38 := update p v37 102 4 .x13 64
  obtain ⟨run38,f38⟩ := step102 (env := env) e f37
  let v39 := update p v38 106 2 .x14 (frame+112)
  obtain ⟨run39,f39⟩ := step106 (env := env) e f38 frame ((updateOther p v37 102 4 .x13 .x2 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x2 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x2 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x2 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans f.sp)))))
  let v40 := update p v39 108 2 .x15 (frame+144)
  obtain ⟨run40,f40⟩ := step108 (env := env) e f39 frame ((updateOther p v38 106 2 .x14 .x2 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x2 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x2 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x2 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x2 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans f.sp))))))
  let v41 := update p v40 110 4 .x17 207
  obtain ⟨run41,f41⟩ := step110 (env := env) e f40
  have val9 : v41.regs.get? .x9 = some p.arg :=
    ((updateOther p v40 110 4 .x17 .x9 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x9 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x9 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x9 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x9 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x9 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x9 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans f.ctx))))))))
  have val18 : v41.regs.get? .x18 = some p.list :=
    ((updateOther p v40 110 4 .x17 .x18 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x18 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x18 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x18 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x18 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x18 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x18 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans f.list))))))))
  have val19 : v41.regs.get? .x19 = some (BitVec.ofNat 64 i) :=
    ((updateOther p v40 110 4 .x17 .x19 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x19 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x19 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x19 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x19 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x19 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x19 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans f.index))))))))
  have val20 : v41.regs.get? .x20 = some fd :=
    ((updateOther p v40 110 4 .x17 .x20 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x20 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x20 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x20 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x20 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x20 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x20 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans f.handle))))))))
  have val21 : v41.regs.get? .x21 = some start :=
    ((updateOther p v40 110 4 .x17 .x21 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x21 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x21 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x21 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x21 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x21 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x21 (start+64) (by decide) (by decide) (by decide)).trans ((updateOther p u 92 2 .x10 .x21 fd (by decide) (by decide) (by decide)).trans f.ptr))))))))
  have val10 : v41.regs.get? .x10 = some fd :=
    ((updateOther p v40 110 4 .x17 .x10 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x10 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x10 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x10 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x10 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x10 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 94 4 .x11 .x10 (start+64) (by decide) (by decide) (by decide)).trans (updateHit p u 92 2 .x10 fd (by decide)))))))))
  have val11 : v41.regs.get? .x11 = some (start+64) :=
    ((updateOther p v40 110 4 .x17 .x11 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x11 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x11 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x11 64 (by decide) (by decide) (by decide)).trans ((updateOther p v36 100 2 .x12 .x11 2048 (by decide) (by decide) (by decide)).trans ((updateOther p v35 98 2 .x12 .x11 1 (by decide) (by decide) (by decide)).trans (updateHit p v34 94 4 .x11 (start+64) (by decide))))))))
  have val12 : v41.regs.get? .x12 = some 2048 :=
    ((updateOther p v40 110 4 .x17 .x12 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x12 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x12 (frame+112) (by decide) (by decide) (by decide)).trans ((updateOther p v37 102 4 .x13 .x12 64 (by decide) (by decide) (by decide)).trans (updateHit p v36 100 2 .x12 2048 (by decide))))))
  have val13 : v41.regs.get? .x13 = some 64 :=
    ((updateOther p v40 110 4 .x17 .x13 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x13 (frame+144) (by decide) (by decide) (by decide)).trans ((updateOther p v38 106 2 .x14 .x13 (frame+112) (by decide) (by decide) (by decide)).trans (updateHit p v37 102 4 .x13 64 (by decide)))))
  have val14 : v41.regs.get? .x14 = some (frame+112) :=
    ((updateOther p v40 110 4 .x17 .x14 207 (by decide) (by decide) (by decide)).trans ((updateOther p v39 108 2 .x15 .x14 (frame+144) (by decide) (by decide) (by decide)).trans (updateHit p v38 106 2 .x14 (frame+112) (by decide))))
  have val15 : v41.regs.get? .x15 = some (frame+144) :=
    ((updateOther p v40 110 4 .x17 .x15 207 (by decide) (by decide) (by decide)).trans (updateHit p v39 108 2 .x15 (frame+144) (by decide)))
  have val17 : v41.regs.get? .x17 = some 207 :=
    (updateHit p v40 110 4 .x17 207 (by decide))
  refine ⟨v41,((((((((pre.append run34).append run35).append run36).append run37).append run38).append run39).append run40).append run41),⟨⟨f41,val9,val18,val19,f.log⟩,hit,val20,val21,h.room,?_⟩⟩
  have regs : args v41 = ⟨207,fd,start+64,2048,64,frame+112,frame+144⟩ := by
    simp only [args,val17,val10,val11,val12,val13,val14,val15,Option.getD_some]
  refine ⟨(f41.stable.controls .cur_privilege (by decide)).trans e.privilege,f41.pc,f41.sp,?_,?_,?_,?_,?_,?_,?_,e.native,?_⟩
  all_goals try first | rw [val17];rfl | rw [val10];rfl | rw [val11];rfl | rw [val12];rfl | rw [val13];rfl | rw [val14];rfl | rw [val15];rfl
  rw [regs]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,f.len,rfl,dataRoom e.geometry h.room,
    sourceRoom e.geometry off,lengthRoom e.geometry⟩

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
