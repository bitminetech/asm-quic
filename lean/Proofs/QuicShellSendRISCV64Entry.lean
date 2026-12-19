import Proofs.QuicShellSockaddrRISCV64Equal
import Proofs.QuicShellSendPeer
import Proofs.QuicShellSendRISCV64Rows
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


variable {off next : Nat} {d : Packet} {fd : Word}

structure Entered (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (off next : Nat) (fd : Word) (t : RAMMachine) : Prop extends Saved c p s t 13 where
  pc : t.regs.get? .PC = some ((image .send .linuxRV).adapter + p.slide)
  sp : t.regs.get? .x2 = some (p.frame .send .linuxRV)
  ret : t.regs.get? .x1 = some (plus p.entry (Send.adapterRet .linuxRV))
  input : t.regs.get? .x10 = some (Send.buffers .linuxRV p off).input
  output : t.regs.get? .x11 = some (Send.buffers .linuxRV p off).output
  length : t.regs.get? .x12 = some (Send.buffers .linuxRV p off).length
  ctx : t.regs.get? .x9 = some p.arg
  here : t.regs.get? .x18 = some (plus p.list next)
  limit : t.regs.get? .x19 = some (plus p.list (Send.stop w))
  row : t.regs.get? .x20 = some (plus p.list off)
  descriptor : t.regs.get? .x22 = some fd
  aligned : next%8 = 0
  startAligned : off%8 = 0

theorem physicalAddr (e : Loaded c l p s) {i : Nat} (hi : i < 160) :
    (plus c.stack i).toNat = c.stack.toNat + i :=
  Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := i) (w := 1) hi (by decide)

theorem physPart (e : Loaded c l p s) {i j : Nat} (fits : i+j ≤ 160) (pos : 0 < j) :
    inside c.frame (plus c.stack i) j :=
  inside_offset e.stackValid (d := i) (w := j) fits pos

theorem partByte (e : Loaded c l p s) (x : Address) (hit : p.part.Contains x) :
    c.mapping.byteAt x = ((model c).reader s).byteAt x := by
  change _ = Quic.ShellSockaddr.RISCV64.read s (c.physical x)
  rw [Quic.ShellSockaddr.RISCV64.read,(e.partBacking x hit).2]
  rfl

theorem adapterEntry {cl : Load .linuxRV} (e : Loaded c l p s)
    (h : Entered c p s w off next fd t)
    (pk : Send.PacketAt ((model c).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent) (bind : Send.Binding cl p) :
    ShellSockaddr.RISCV64.Admitted cl ⟨child c p t off,d.peer.family⟩ := by
  have g := e.geometry
  have ext := Send.regions g e.child (stackAlign g) room h.startAligned
  have inp := Send.inputRoom g room
  have top : (Send.buffers .linuxRV p off).input.toNat + 32 < 2^64 := Nat.lt_of_le_of_lt inp.2 g.endPtr
  have out := physPart e (i := 112) (j := 32) (by decide) (by decide)
  have len := physPart e (i := 144) (j := 8) (by decide) (by decide)
  have ofit := Nat.le_trans out.2 e.stackValid
  have lfit := Nat.le_trans len.2 e.stackValid
  have peer := Send.peerBytes g room pk c.mapping.byteAt (partByte e)
  have al : (p.frame .send .linuxRV).toNat % 16 = 0 := by
    rw [g.frame_nat]
    have align : p.sp.toNat%16 = 0 := g.align
    change (p.sp.toNat-160)%16 = 0
    omega
  refine ⟨Send.placement g e.child bind _ bind.target.symm rfl,?_,e.childAlign,ofit,lfit⟩
  have f := h.stable
  refine ⟨e.platformRAM t f,ext,h.pc,h.input,h.output,h.length,h.sp,h.ret,al,
    e.alignedCode 106 (by decide),e.child.code,Option.some.inj pk.family,?_,
    (f.controls _ (by decide)).trans e.misa,(f.controls _ (by decide)).trans e.supervisor,
    (f.controls _ (by decide)).trans e.machine,(f.controls _ (by decide)).trans e.privilege,
    ?_,e.mode t f,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change mappedBytes c.mapping (plus p.list off+24+8) 8 =
      (ShellSockaddr.portAt c.mapping.byteAt (Send.buffers .linuxRV p off).input).zeroExtend 64
    rw [peer.1,BitVec.add_assoc]
    exact Option.some.inj pk.port
  · obtain ⟨bits,reg,clear⟩ := e.mstatus
    exact ⟨bits,(f.controls _ (by decide)).trans reg,clear⟩
  · exact fun i hi => (e.childFetch _ f i hi).1
  · intro i hi
    have ok := (e.childFetch _ f i hi).2
    exact ⟨ok.1,ok.2.1,ok.2.2.1⟩
  · exact fun i hi => (e.childFetch _ f i hi).2.2.2.2
  · intro i width hit
    have limits : i + width ≤ 32 ∧ (width = 4 ∨ width = 8) ∧ i % width = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    have sub := Send.subroom inp top i width limits.1
    apply e.childRead t f _ _ sub limits.2.1
    have start := ext.inputExtent.1
    have eq := Quic.HeapAlloc.Registered.offset_nat
      (r := Region.mk (Send.buffers .linuxRV p off).input 32) ext.inputExtent.2
      (d := i) (w := width) limits.1 (by omega)
    change ((Send.buffers .linuxRV p off).input + BitVec.ofNat 64 i).toNat % width = 0
    rw [eq]
    change ((Send.buffers .linuxRV p off).input.toNat + i)%width = 0
    rcases limits.2.1 with rfl|rfl <;> omega
  · intro u fr
    refine ⟨?_,e.childWrite t f u fr 144 8 (by decide) (by decide) (by decide) (by decide)⟩
    intro i width hit
    have limits : 112 + i+width ≤ 152 ∧ width ∈ [2,4,8] ∧ (112 + i)%width = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    have grant := e.childWrite t f u fr (112 + i) width (by omega) limits.1 limits.2.1 limits.2.2
    rw [← Send.plus_add,← Send.plus_add] at grant
    exact grant
  · intro x hx hy
    have a := (Send.withinSelf ofit hx).2
    have b := (Send.withinSelf lfit hy).1
    change x.toNat < (plus c.stack 112).toNat + 32 at a
    change (plus c.stack 144).toNat ≤ x.toNat at b
    rw [physicalAddr e (by decide)] at a
    rw [physicalAddr e (by decide)] at b
    omega
  · exact fun x hx => e.stackSafe x (Send.withinRegion e.stackValid out hx)
  · exact fun x hx => e.stackSafe x (Send.withinRegion e.stackValid len hx)

end Quic.ShellUDP.RISCV64.SendProof
