import Proofs.QuicIdleResetX86_64Call
import Proofs.QuicPTOPeriodUncappedX86_64Equal

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (apart connectionSize extent PublicWords)
open Quic.PTOPeriodUncapped.X86_64 (address PeriodIO)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem callRead (base : Word) (s : Cpu) (wait a : Word) (n : Nat)
    (d : apart a n (frameBase s) 72) (i : Nat) (hi : i < n) :
    (callMemory base s wait).read (address a i) = s.mem.read (address a i) := by
  apply (foldRead (callWords base s wait) a n (spilled s) (callApart base s wait d) i hi).trans
  exact foldRead (savedWords s) a n s.mem (savedApart s d) i hi

private theorem leafImage (base : Word) (s : Cpu) (wait : Word) (r w x : Word → Prop)
    (e : Entry base s r w x) :
    Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) (callMemory base s wait) =
      Quic.PTOPeriodUncapped.X86_64.byteImage := by
  rw [← e.ptoImage]
  unfold Quic.PTOPeriodUncapped.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (callRead base s wait _ _ e.ptoStack i (List.mem_range.mp hi))

theorem leafReady (base : Word) (s u : Cpu) (wait : Word) (r w x : Word → Prop)
    (e : Entry base s r w x) (live : u.ms = none) (ip : u.rip = ptoBase base)
    (df : u.flags.df = false) (mem : u.mem = callMemory base s wait)
    (conn : u.regs.rdi = s.regs.rdi) (stack : u.regs.rsp = frameBase s)
    (space : u.regs.rsi = frameBase s+40) (output : u.regs.rdx = frameBase s+48) :
    Quic.PTOPeriodUncapped.X86_64.Entry (ptoBase base) u r w x ∧ PeriodIO u r ∧
      Quic.PTOPeriodUncapped.X86_64.inputs u =
        ⟨2, (inputs s).smoothUs, (inputs s).varianceUs, (inputs s).ackDelayUs, (inputs s).ptoCount⟩ ∧
      u.mem.readSize .q u.regs.rsp = continuation base := by
  let f := frameBase s
  have low := e.stackLow
  have high := e.stackHigh
  have alignment := e.stackAligned
  have natFrame : f.toNat = s.regs.rsp.toNat - 64 := by
    exact BitVec.toNat_sub_of_le (x := s.regs.rsp) (y := 64#64) low
  have atLocal (n : Nat) (bound : n ≤ 64) : extent (f + BitVec.ofNat 64 n) 8 ↔ n % 8 = 0 := by
    have frameSum : (f + BitVec.ofNat 64 n).toNat = f.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
        Nat.mod_eq_of_lt (by omega : f.toNat + n < 2^64)]
    unfold extent
    rw [frameSum, natFrame]
    omega
  have readStack (off i : Nat) (h : off+i < 72) : r (address (f+BitVec.ofNat 64 off) i) := by
    change r (address f off + BitVec.ofNat 64 i)
    rw [sumAddr]
    exact e.stackReadable (off+i) h
  have writeStack (off i : Nat) (h : off+i < 64) : w (address (f+BitVec.ofNat 64 off) i) := by
    change w (address f off + BitVec.ofNat 64 i)
    rw [sumAddr]
    exact e.stackWritable (off+i) h
  have ret : u.mem.readSize .q u.regs.rsp = continuation base := by
    rw [mem, stack]
    simp only [callMemory, callWords, List.foldl_cons, List.foldl_nil]
    exact read_write_word (((spilled s).writeSize .q (f+32) wait).writeSize .q (f+40) 2) f (continuation base)
  have leaf : Quic.PTOPeriodUncapped.X86_64.Entry (ptoBase base) u r w x := {
    image := (congrArg (Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base)) mem).trans (leafImage base s wait r w x e)
    live := live
    ip := ip
    codeExtent := e.ptoExtent
    codeExecutable := e.ptoExecutable
    canonicalCode := e.ptoCanonical
    canonicalSpace := space.symm ▸ e.stackCanonical 40 (by decide)
    canonicalReturn := ret.symm ▸ e.codeCanonical 116 (by decide)
    connExtent := conn.symm ▸ e.connExtent
    spaceExtent := space.symm ▸ (atLocal 40 (by decide)).mpr (by decide)
    outputExtent := output.symm ▸ (atLocal 48 (by decide)).mpr (by decide)
    stackExtent := by rw [stack]; change f.toNat+8 ≤ 2^64; omega
    stackAligned := by rw [stack]; change f.toNat%16 = 8; omega
    directionClear := df
    spaceReadable := by rw [space]; intro i hi; exact readStack 40 i (by omega)
    stackReadable := by rw [stack]; intro i hi; exact e.stackReadable i (by omega)
    outputWritable := by rw [output]; intro i hi; exact writeStack 48 i (by omega)
    connSpace := by
      rw [conn, space]
      simpa only [BitVec.add_zero] using subApart e.connStack (i := 0) (j := 40)
        (m := connectionSize) (n := 8) (by omega) (by decide)
    connOutput := by
      rw [conn, output]
      simpa only [BitVec.add_zero] using subApart e.connStack (i := 0) (j := 48)
        (m := connectionSize) (n := 8) (by omega) (by decide)
    spaceOutput := by rw [space, output]; exact separateOffset f (i := 40) (j := 48) (by decide) (by decide)
    stackOutput := by
      rw [stack, output]
      simpa only [BitVec.add_zero] using separateOffset f (i := 0) (j := 48)
        (m := 8) (n := 8) (by decide) (by decide)
    codeOutput := by
      rw [output]
      simpa only [BitVec.add_zero] using subApart e.ptoStack (i := 0) (j := 48)
        (m := Quic.PTOPeriodUncapped.X86_64.byteImage.length) (n := 8) (by omega) (by decide) }
  have io : PeriodIO u r := by
    unfold PeriodIO
    rw [conn, output]
    refine ⟨fun off ho => e.connReadable off ?_, e.stackCanonical 48 (by decide)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ⊢
    exact Or.inr (Or.inr (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using ho))
  have field (off : Nat) (bound : off+8 ≤ connectionSize) :
      u.mem.readSize .q (s.regs.rdi+BitVec.ofNat 64 off) =
        s.mem.readSize .q (s.regs.rdi+BitVec.ofNat 64 off) := by
    rw [mem]
    apply read_word_unchanged
    intro i hi
    have sep := subApart e.connStack (i := off) (j := 0) (m := 8) (n := 72) bound (by decide)
    simp only [BitVec.add_zero] at sep
    exact callRead base s wait _ _ sep i hi
  have spaceWord : u.mem.readSize .q u.regs.rsi = 2 := by
    rw [mem, space]
    simp only [callMemory, callWords, List.foldl_cons, List.foldl_nil]
    let saved := (spilled s).writeSize .q (f+32) wait
    let periodSpace := saved.writeSize .q (f+40) 2
    change (periodSpace.writeSize .q f (continuation base)).readSize .q (f+40) = 2
    have sep : apart (f+40) 8 f 8 := apartSymm (by
      simpa only [BitVec.add_zero] using separateOffset f (i := 0) (j := 40)
        (m := 8) (n := 8) (by decide) (by decide))
    exact (stableWord _ _ _ _ sep).trans (read_write_word saved _ _)
  have hs := field 0x8e0 (by decide)
  have hv := field 0x8e8 (by decide)
  have hd := field 0x830 (by decide)
  have hc := field 0x8f8 (by decide)
  refine ⟨leaf, io, ?_, ret⟩
  change PublicWords.mk (u.mem.readSize .q u.regs.rsi)
    (u.mem.readSize .q (u.regs.rdi+2272#64)) (u.mem.readSize .q (u.regs.rdi+2280#64))
    (u.mem.readSize .q (u.regs.rdi+2096#64)) (u.mem.readSize .q (u.regs.rdi+2296#64)) = _
  rw [conn, spaceWord, hs, hv, hd, hc]
  rfl

end Quic.IdleReset.X86_64
