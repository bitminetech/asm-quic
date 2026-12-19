import Proofs.QuicShellSockaddrRISCV64Equal
import Proofs.QuicShellBindPeer
import Proofs.QuicShellBindRISCV64Only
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
variable {r : Report}

structure EncodedEntry (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (r : Report) (fd : Word) (t : RAMMachine) : Prop extends Saved c p s t 13, Kept c p s t r (some fd) where
  pc : t.regs.get? .PC = some (ShellSockaddr.Registered.linkedEntry .linuxRV + p.slide)
  sp : t.regs.get? .x2 = some (p.frame .bind .linuxRV)
  ret : t.regs.get? .x1 = some (resume .linuxRV p (.encode w.address))
  a0 : t.regs.get? .x10 = some (encodeBuffers .linuxRV p).input
  a1 : t.regs.get? .x11 = some (encodeBuffers .linuxRV p).output
  a2 : t.regs.get? .x12 = some (encodeBuffers .linuxRV p).length

theorem physicalAddr (e : Loaded c l p s) {i : Nat} (hi : i < 160) :
    (plus c.stack i).toNat = c.stack.toNat + i :=
  Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := i) (w := 1) hi (by decide)

theorem physPart (e : Loaded c l p s) {i j : Nat} (fits : i+j ≤ 160) (pos : 0 < j) :
    inside c.frame (plus c.stack i) j :=
  inside_offset e.stackValid (d := i) (w := j) fits pos

theorem inputByte (e : Loaded c l p s) (x : Address) (hit : p.request.Contains x) :
    c.mapping.byteAt x = ((model c).reader s).byteAt x := by
  change _ = Quic.ShellSockaddr.RISCV64.read s (c.physical x)
  rw [Quic.ShellSockaddr.RISCV64.read,(e.inputBacking x hit).2]
  rfl

theorem portAt (e : Loaded c l p s) (input : Inputs .linux ((model c).reader s) p w) :
    mappedBytes c.mapping (p.input+8) 8 = w.address.port.zeroExtend 64 := by
  have each (i : Nat) (hi : i < 8) :
      c.mapping.byteAt (plus (p.input+8) i) =
        Quic.ShellSockaddr.RISCV64.read s (plus (c.physical (p.input+8)) i) := by
    have hit := offset_in e.geometry.request
      (Bind.requestSub e.geometry (i := 8) (w := 8) (by decide) (by decide)) hi
    have eq : c.physical (plus (p.input+8) i) = plus (c.physical (p.input+8)) i := by
      change c.physical (plus p.input 8 + BitVec.ofNat 64 i) =
        plus (c.physical (plus p.input 8)) i
      rw [Bind.plus_add,e.inputMap _ (by omega),e.inputMap _ (by decide)]
      exact (Bind.plus_add _ _ _).symm
    rw [← eq]
    unfold Quic.ShellSockaddr.RISCV64.read
    change p.request.Contains (plus (p.input+8) i) at hit
    rw [(e.inputBacking _ hit).2];rfl
  have first : c.mapping.byteAt (p.input+8) =
      Quic.ShellSockaddr.RISCV64.read s (c.physical (p.input+8)) := by
    simpa [plus] using each 0 (by decide)
  refine Eq.trans ?_ (show word s (c.physical (p.input+8)) = _ from Option.some.inj input.port)
  generalize p.input+8 = ptr at *
  simp only [mappedBytes,word,BitVec.add_assoc,BitVec.reduceAdd]
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),
    each 3 (by decide),each 2 (by decide),each 1 (by decide),first]
  rfl

theorem encodeEntry {cl : Load .linuxRV} (e : Loaded c l p s)
    (h : EncodedEntry c p s w r fd t)
    (pk : Inputs .linux ((model c).reader s) p w)
    (bind : Binding cl p (.encode w.address) .encode) :
    ShellSockaddr.RISCV64.Admitted cl ⟨encoder c p t w.address,w.address.family⟩ := by
  have g := e.geometry
  have ext := Bind.encodeRegions g e.encodeText (stackAlign g)
  have out := physPart e (i := 112) (j := 32) (by decide) (by decide)
  have len := physPart e (i := 144) (j := 8) (by decide) (by decide)
  have ofit := Nat.le_trans out.2 e.stackValid
  have lfit := Nat.le_trans len.2 e.stackValid
  have peer := Bind.peerBytes g pk c.mapping.byteAt (inputByte e)
  have al : (p.frame .bind .linuxRV).toNat % 16 = 0 := by
    rw [g.frame_nat]
    have align : p.sp.toNat%16 = 0 := g.align
    change (p.sp.toNat-160)%16 = 0
    omega
  refine ⟨Bind.encodePlacement g e.encodeText bind _ (Bind.encodeTarget bind).symm rfl,?_,e.encodeAlign,ofit,lfit⟩
  have f := h.stable
  refine ⟨e.platformRAM t f,ext,h.pc,h.a0,h.a1,h.a2,h.sp,h.ret,al,
    e.alignedCode 198 (by decide),e.encodeText.code,familyAt e pk,?_,
    (f.controls _ (by decide)).trans e.misa,(f.controls _ (by decide)).trans e.supervisor,
    (f.controls _ (by decide)).trans e.machine,(f.controls _ (by decide)).trans e.privilege,
    ?_,e.mode t f,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change mappedBytes c.mapping (p.input+8) 8 =
      (ShellSockaddr.portAt c.mapping.byteAt (encodeBuffers .linuxRV p).input).zeroExtend 64
    erw [peer.1]
    exact portAt e pk
  · obtain ⟨bits,reg,clear⟩ := e.mstatus
    exact ⟨bits,(f.controls _ (by decide)).trans reg,clear⟩
  · exact fun i hi => (e.encodeFetch _ f i hi).1
  · intro i hi
    have ok := (e.encodeFetch _ f i hi).2
    exact ⟨ok.1,ok.2.1,ok.2.2.1⟩
  · exact fun i hi => (e.encodeFetch _ f i hi).2.2.2.2
  · intro i width hit
    have limits : i + width ≤ 32 ∧ (width = 4 ∨ width = 8) ∧ i % width = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    have sub := Bind.requestSub g limits.1 (by omega)
    apply e.encodeRead t f _ _ sub limits.2.1
    have start := ext.inputExtent.1
    have eq := Quic.HeapAlloc.Registered.offset_nat
      (r := Region.mk (encodeBuffers .linuxRV p).input 32) ext.inputExtent.2
      (d := i) (w := width) limits.1 (by omega)
    change ((encodeBuffers .linuxRV p).input + BitVec.ofNat 64 i).toNat % width = 0
    rw [eq]
    change ((encodeBuffers .linuxRV p).input.toNat + i)%width = 0
    rcases limits.2.1 with rfl|rfl <;> omega
  · intro u fr
    refine ⟨?_,e.encodeWrite t f u fr 144 8 (by decide) (by decide) (by decide) (by decide)⟩
    intro i width hit
    have limits : 112 + i+width ≤ 152 ∧ width ∈ [2,4,8] ∧ (112 + i)%width = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    have grant := e.encodeWrite t f u fr (112 + i) width (by omega) limits.1 limits.2.1 limits.2.2
    rw [← Bind.plus_add,← Bind.plus_add] at grant
    exact grant
  · intro x hx hy
    have a := (Bind.withinSelf ofit hx).2
    have b := (Bind.withinSelf lfit hy).1
    change x.toNat < (plus c.stack 112).toNat + 32 at a
    change (plus c.stack 144).toNat ≤ x.toNat at b
    rw [physicalAddr e (by decide)] at a
    rw [physicalAddr e (by decide)] at b
    omega
  · exact fun x hx => e.stackSafe x (Bind.withinRegion e.stackValid out hx)
  · exact fun x hx => e.stackSafe x (Bind.withinRegion e.stackValid len hx)


end Quic.ShellUDP.Bind.RISCV64.BindProof
