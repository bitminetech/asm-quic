import Proofs.QuicShellSendArguments
import Proofs.QuicShellSendRISCV64Return
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
set_option linter.unusedSimpArgs false


open Quic.ShellSockaddr (nativeLength)
open Quic.ShellSend (request)
variable {off next : Nat} {d : Packet} {fd : Word}

theorem read15 (s : RAMMachine) (value : Address) (known : s.regs.get? .x15 = some value) :
    (rX_bits (r 15)).run s = .ok value s := by
  simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read s .x15 value known]

theorem write15 (s : RAMMachine) (value : Address) :
    (wX_bits (r 15) value).run s = .ok () (put s .x15 value) := rfl

theorem step106 (e : Loaded c l p s) (f : At c p s t 13 106)
    (src : t.regs.get? .x2 = some (p.frame .send .linuxRV)) (value : Word)
    (word : Holds t (plus c.stack 144) value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 106 2 (.frame .read 144 8)]
      (update p t 106 2 .x15 value) ∧
    At c p s (update p t 106 2 .x15 value) 13 108 := by
  refine regStep e f (by decide) (by decide) (decoded106 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 106 2
    have fu := f.toSaved.nextPC 106 2
    have src' := read2 u _ ((read_put_other _ .nextPC .x2 _ (by decide)).trans src)
    change (execute_LOAD 144 (r 2) (r 15) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write15 u value)
    change (vmem_read (r 2) (144#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · exact e.restore _ fu.stable 144 (by decide) (by decide) value word
    · exact alignedOffset _ _ (stackAlign e.geometry) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 106 (by decide)]
    change (do let x ← t.regs.get? .x2
               pure (⟨plus p.entry 106,2,[(.read,x+144,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step108 (e : Loaded c l p s) (f : At c p s t 13 108)
    (x : Word) (hx : t.regs.get? .x22 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 108 2 .none]
      (update p t 108 2 .x10 x) ∧
    At c p s (update p t 108 2 .x10 x) 13 110 := by
  refine regStep e f (by decide) (by decide) (decoded108 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 108 2
    have rx := read22 u x ((read_put_other _ .nextPC .x22 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by
      erw [BitVec.zero_add];exact write10 u x
    exact executeAdd u (r 0) (r 22) (r 10) 0 x zero rx _ wr
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 108 (by decide)]
    rfl

theorem step110 (e : Loaded c l p s) (f : At c p s t 13 110)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 110 4 .none]
      (update p t 110 4 .x11 (x+64)) ∧
    At c p s (update p t 110 4 .x11 (x+64)) 13 114 := by
  refine regStep e f (by decide) (by decide) (decoded110 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 110 4
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    exact add_immediate 64 (r 20) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 110 (by decide)]
    rfl

theorem step118 (e : Loaded c l p s) (f : At c p s t 13 118) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 118 4 .none]
      (update p t 118 4 .x13 64) ∧
    At c p s (update p t 118 4 .x13 64) 13 122 := by
  refine regStep e f (by decide) (by decide) (decoded118 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 118 4
    exact add_immediate 64 (r 0) (r 13) 0 rfl (write13 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 118 (by decide)]
    rfl

theorem step122 (e : Loaded c l p s) (f : At c p s t 13 122)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 122 2 .none]
      (update p t 122 2 .x14 (x+112)) ∧
    At c p s (update p t 122 2 .x14 (x+112)) 13 124 := by
  refine regStep e f (by decide) (by decide) (decoded122 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 122 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 14) x rx (write14 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 122 (by decide)]
    rfl

theorem step124 (e : Loaded c l p s) (f : At c p s t 13 124) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 124 4 .none]
      (update p t 124 4 .x17 206) ∧
    At c p s (update p t 124 4 .x17 206) 13 128 := by
  refine regStep e f (by decide) (by decide) (decoded124 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 124 4
    exact add_immediate 206 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 124 (by decide)]
    rfl


structure Prepared (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (next : Nat) (q : Query) (t : RAMMachine) : Prop extends LoopState c p s w next 128 t where
  ready : Ready c p t .kernel q

theorem prepare_linux (e : Loaded c l p s)
    (h : Encoded c p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model c).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine c p) p.ret u (Send.payloadPlan p off .linuxRV) t ∧
      Prepared c p s w next (.sendto off (request .linux fd d)) t := by
  let v37 := update p u 106 2 .x15 (BitVec.ofNat 64 (nativeLength d.peer.family))
  obtain ⟨run37,f37⟩ := step106 e h.toAt h.sp _ h.size
  let v38 := update p v37 108 2 .x10 fd
  obtain ⟨run38,f38⟩ := step108 e f37 fd ((updateOther p u 106 2 .x15 .x22 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide) (by decide) (by decide)).trans h.descriptor)
  let v39 := update p v38 110 4 .x11 (plus p.list off+64)
  obtain ⟨run39,f39⟩ := step110 e f38 _ ((updateOther p v37 108 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 106 2 .x15 .x20 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide) (by decide) (by decide)).trans h.row))
  let v40 := update p v39 114 4 .x12 (BitVec.ofNat 64 d.payload.length)
  obtain ⟨run40,f40⟩ := step114 e f39 off (by omega) h.startAligned ((updateOther p v38 110 4 .x11 .x20 (plus p.list off+64) (by decide) (by decide) (by decide)).trans ((updateOther p v37 108 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 106 2 .x15 .x20 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide) (by decide) (by decide)).trans h.row))) (BitVec.ofNat 64 d.payload.length) (Option.some.inj pk.count)
  let v41 := update p v40 118 4 .x13 64
  obtain ⟨run41,f41⟩ := step118 e f40
  let v42 := update p v41 122 2 .x14 (p.frame .send .linuxRV+112)
  obtain ⟨run42,f42⟩ := step122 e f41 _ f41.sp
  let v43 := update p v42 124 4 .x17 206
  obtain ⟨run43,f43⟩ := step124 e f42
  have x9 := ((updateOther p v42 124 4 .x17 .x9 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x9 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x9 64 (by decide) (by decide) (by decide)).trans ((updateOther p v39 114 4 .x12 .x9 (BitVec.ofNat 64 d.payload.length) (by decide) (by decide) (by decide)).trans ((updateOther p v38 110 4 .x11 .x9 (plus p.list off+64) (by decide) (by decide) (by decide)).trans ((updateOther p v37 108 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 106 2 .x15 .x9 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide) (by decide) (by decide)).trans h.ctx)))))))
  have x18 := ((updateOther p v42 124 4 .x17 .x18 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x18 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x18 64 (by decide) (by decide) (by decide)).trans ((updateOther p v39 114 4 .x12 .x18 (BitVec.ofNat 64 d.payload.length) (by decide) (by decide) (by decide)).trans ((updateOther p v38 110 4 .x11 .x18 (plus p.list off+64) (by decide) (by decide) (by decide)).trans ((updateOther p v37 108 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 106 2 .x15 .x18 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide) (by decide) (by decide)).trans h.here)))))))
  have x19 := ((updateOther p v42 124 4 .x17 .x19 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x19 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x19 64 (by decide) (by decide) (by decide)).trans ((updateOther p v39 114 4 .x12 .x19 (BitVec.ofNat 64 d.payload.length) (by decide) (by decide) (by decide)).trans ((updateOther p v38 110 4 .x11 .x19 (plus p.list off+64) (by decide) (by decide) (by decide)).trans ((updateOther p v37 108 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 106 2 .x15 .x19 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide) (by decide) (by decide)).trans h.limit)))))))
  have x10 := ((updateOther p v42 124 4 .x17 .x10 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x10 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x10 64 (by decide) (by decide) (by decide)).trans ((updateOther p v39 114 4 .x12 .x10 (BitVec.ofNat 64 d.payload.length) (by decide) (by decide) (by decide)).trans ((updateOther p v38 110 4 .x11 .x10 (plus p.list off+64) (by decide) (by decide) (by decide)).trans (updateHit p v37 108 2 .x10 fd (by decide)))))))
  have x11 := ((updateOther p v42 124 4 .x17 .x11 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x11 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x11 64 (by decide) (by decide) (by decide)).trans ((updateOther p v39 114 4 .x12 .x11 (BitVec.ofNat 64 d.payload.length) (by decide) (by decide) (by decide)).trans (updateHit p v38 110 4 .x11 (plus p.list off+64) (by decide))))))
  have x12 := ((updateOther p v42 124 4 .x17 .x12 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x12 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x12 64 (by decide) (by decide) (by decide)).trans (updateHit p v39 114 4 .x12 (BitVec.ofNat 64 d.payload.length) (by decide)))))
  have x13 := ((updateOther p v42 124 4 .x17 .x13 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x13 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans (updateHit p v40 118 4 .x13 64 (by decide))))
  have x14 := ((updateOther p v42 124 4 .x17 .x14 206 (by decide) (by decide) (by decide)).trans (updateHit p v41 122 2 .x14 (p.frame .send .linuxRV+112) (by decide)))
  have x15 := ((updateOther p v42 124 4 .x17 .x15 206 (by decide) (by decide) (by decide)).trans ((updateOther p v41 122 2 .x14 .x15 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v40 118 4 .x13 .x15 64 (by decide) (by decide) (by decide)).trans ((updateOther p v39 114 4 .x12 .x15 (BitVec.ofNat 64 d.payload.length) (by decide) (by decide) (by decide)).trans ((updateOther p v38 110 4 .x11 .x15 (plus p.list off+64) (by decide) (by decide) (by decide)).trans ((updateOther p v37 108 2 .x10 .x15 fd (by decide) (by decide) (by decide)).trans (updateHit p u 106 2 .x15 (BitVec.ofNat 64 (nativeLength d.peer.family)) (by decide))))))))
  have x17 := (updateHit p v42 124 4 .x17 206 (by decide))
  refine ⟨v43,((((((run37.append run38).append run39).append run40).append run41).append run42).append run43),⟨⟨f43,x9,x18,x19,h.aligned⟩,?_⟩⟩
  change Ready c p v43 .kernel (.sendto off (request .linux fd d))
  refine ⟨(f43.stable.controls _ (by decide)).trans e.privilege,f43.pc,f43.sp,
    by rw [x17];rfl,by rw [x10];rfl,by rw [x11];rfl,by rw [x12];rfl,
    by rw [x13];rfl,by rw [x14];rfl,by rw [x15];rfl,?_⟩
  have same (v : Address) (hit : p.part.Contains v) :
      ShellSockaddr.RISCV64.read v43 (c.physical v) = ((model c).reader s).byteAt v := by
    unfold ShellSockaddr.RISCV64.read
    rw [f43.stable.protectedBytes _ (e.partBacking v hit).1]
    rfl
  refine Send.arguments e.geometry (args v43) _ small fits pk same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.dest
  · exact ⟨rfl,by simp only [args,v43,x17];rfl⟩
  all_goals simp only [args,v43,x10,x11,x12,x13,x14,x15] <;> rfl

end Quic.ShellUDP.RISCV64.SendProof
