import Proofs.QuicTPReadRISCV64Decode

noncomputable section
namespace Quic.TPRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TPRead.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

inductive Encoding where
  | small (word : BitVec 16)
  | full (word : BitVec 32)
  deriving DecidableEq

def encoding (off : Nat) : Encoding :=
  if isRVC (halfword off) then .small (halfword off)
  else .full (halfword (off + 2) ++ halfword off)

def Accepted (s : RAMMachine) : Encoding → Prop
  | .small bits => ∃ op, (encdec_compressed_backwards bits).run s = .ok op s ∧ supported op = true
  | .full bits => ∃ op, (encdec_backwards bits).run s = .ok op s ∧ supported op = true

variable (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (mul : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s)

private def dictionary : List Encoding :=
  [.small 0x716d, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x89aa, .small 0x8a2e,
   .small 0x4a81, .small 0xf902, .small 0x62c1, .small 0x12dd,
   .small 0xfd16, .small 0xe182, .small 0xe582, .small 0xe982,
   .small 0xed82, .small 0x428d, .small 0xf196, .small 0x6299,
   .full 0x1a828293, .small 0xf596, .small 0x4289, .small 0xf996,
   .full 0x3349f563, .small 0x854e, .small 0x85d2, .full 0x04b57463,
   .small 0xe92a, .full 0x40a586b3, .small 0x4721, .full 0x00d77363,
   .small 0x86ba, .small 0xfcb6, .small 0x1898, .small 0x4781,
   .full 0x00f50833, .full 0x00084803, .full 0x00f708b3, .full 0x01088023,
   .small 0x0785, .full 0xfed7e7e3, .small 0x853a, .full 0x00870593,
   .full 0x01070613, .full 0xafefb0ef, .small 0xe511, .small 0x660a,
   .small 0x65aa, .small 0x654a, .small 0x9532, .small 0xa019,
   .small 0x4501, .small 0x4581, .full 0x38050463, .small 0x8b2e,
   .full 0xaaafb0ef, .full 0x32050a63, .small 0x8bae, .full 0x40aa02b3,
   .full 0x3372e563, .full 0x01798c33, .small 0x42c1, .full 0x2762e463,
   .small 0x4285, .full 0x016292b3, .full 0x005af333, .full 0x30031863,
   .full 0x005aeab3, .full 0x100b0563, .full 0x145b0663, .small 0x42b1,
   .full 0x1a5b0163, .small 0x42b5, .small 0x42bd, .full 0x1a5b0363,
   .full 0x1e5b0063, .small 0x85e2, .full 0xa0cfb0ef, .full 0x29851b63,
   .full 0x005b1463, .small 0xf92e, .small 0xaad1, .full 0x005b1863,
   .full 0x4b000293, .full 0x2655ef63, .small 0xfd2e, .small 0xa2c9,
   .small 0x4291, .small 0xe1ae, .small 0xaa65, .small 0x4295,
   .small 0xe5ae, .small 0xa27d, .small 0x4299, .small 0xe9ae,
   .small 0xa255, .small 0x42a1, .small 0x12f2, .full 0x24b2e763,
   .small 0xedae, .small 0xaa49, .small 0x42a5, .full 0x005b1763,
   .full 0x22b2ee63, .small 0xa249, .small 0x42a9, .small 0x42d1,
   .full 0x22b2e763, .small 0xf1ae, .small 0xaa8d, .small 0x42ad,
   .full 0x005b1b63, .small 0x6291, .full 0x2055ff63, .full 0x3e800293,
   .full 0x025585b3, .small 0xf5ae, .small 0xaaa9, .small 0x42b9,
   .full 0x145b1b63, .full 0x2055e363, .small 0xf9ae, .small 0xa2a9,
   .full 0x0104b283, .full 0x1e029d63, .full 0x1f72ea63, .small 0x1888,
   .full 0x000b8c63, .small 0x82ce, .small 0x832a, .full 0x0002c383,
   .full 0x00730023, .small 0x0285, .small 0x0305, .full 0xff829ae3,
   .small 0x4381, .small 0xf15e, .small 0x110c, .full 0x0e848613,
   .small 0x1134, .full 0xd7dff0ef, .small 0xf882, .small 0xfc82,
   .small 0xe102, .small 0xe502, .small 0x752a, .full 0x1a050e63,
   .small 0xa209, .full 0x1a029963, .full 0x1a5b9663, .small 0x19a8,
   .small 0x85ce, .small 0x4641, .small 0xf132, .small 0x962a,
   .small 0xf532, .full 0x00b56633, .small 0x8a1d, .small 0xe611,
   .small 0x1110, .full 0x925fa0ef, .small 0xa805, .small 0x760a,
   .full 0x00b566b3, .small 0x8a9d, .small 0xea91, .full 0x00e66863,
   .small 0x619c, .small 0xe11c, .small 0x0521, .small 0x05a1,
   .small 0x1661, .small 0xbfcd, .small 0xca09, .full 0x0005c783,
   .full 0x00f50023, .small 0x0505, .small 0x0585, .small 0x167d,
   .small 0xbfc5, .small 0xa05d, .full 0x140b9d63, .small 0xa045,
   .full 0x14029863, .small 0xa859, .full 0x1572e463, .full 0x10848613,
   .full 0xcd1ff0ef, .full 0x10050863, .small 0xa899, .full 0x10029363,
   .full 0x0484b283, .small 0x4f85, .small 0x0fae, .full 0x01f2f2b3,
   .full 0x0e028b63, .full 0x0f72e863, .full 0x12848613, .full 0xc79ff0ef,
   .small 0xcd45, .small 0x89e2, .small 0xb9e1, .small 0x62a1,
   .full 0x005af2b3, .full 0x0a028663, .full 0x02029363, .full 0x001af293,
   .full 0x08028e63, .full 0x00028763, .full 0x08028163, .full 0x7f848293,
   .small 0x734a, .full 0x0062b023, .small 0x736a, .full 0x0062b423,
   .small 0x630e, .full 0x0062b823, .small 0x632e, .full 0x0062bc23,
   .small 0x634e, .full 0x0262b023, .small 0x636e, .full 0x0262b423,
   .small 0x730e, .full 0x0262b823, .small 0x732e, .full 0x0262bc23,
   .small 0x734e, .full 0x0462b023, .full 0x004af293, .full 0x00028f63,
   .small 0x72ee, .small 0x6312, .full 0x0854b823, .full 0x0864bc23,
   .small 0x6fc1, .full 0x01f2e2b3, .full 0x0454b423, .full 0x7ff48f93,
   .full 0x009fb283, .full 0x041fb303, .full 0x00537363, .small 0x8316,
   .full 0x046fb0a3, .small 0xa011, .small 0x4521, .small 0x6082,
   .small 0x6422, .small 0x64c2, .small 0x6962, .small 0x7982,
   .small 0x7a22, .small 0x7ac2, .small 0x7b62, .small 0x6b86,
   .small 0x6c26, .small 0x6cc6, .small 0x6d66, .small 0x7d86,
   .small 0x6151, .small 0x8082]

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (mul : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x716d, decode_716d s zca⟩,
   ⟨.small 0xe006, decode_e006 s zca⟩,
   ⟨.small 0xe422, decode_e422 s zca⟩,
   ⟨.small 0xe826, decode_e826 s zca⟩,
   ⟨.small 0xec4a, decode_ec4a s zca⟩,
   ⟨.small 0xf04e, decode_f04e s zca⟩,
   ⟨.small 0xf452, decode_f452 s zca⟩,
   ⟨.small 0xf856, decode_f856 s zca⟩,
   ⟨.small 0xfc5a, decode_fc5a s zca⟩,
   ⟨.small 0xe0de, decode_e0de s zca⟩,
   ⟨.small 0xe4e2, decode_e4e2 s zca⟩,
   ⟨.small 0xe8e6, decode_e8e6 s zca⟩,
   ⟨.small 0xecea, decode_ecea s zca⟩,
   ⟨.small 0xf0ee, decode_f0ee s zca⟩,
   ⟨.small 0x89aa, decode_89aa s zca⟩,
   ⟨.small 0x8a2e, decode_8a2e s zca⟩,
   ⟨.small 0x4a81, decode_4a81 s zca⟩,
   ⟨.small 0xf902, decode_f902 s zca⟩,
   ⟨.small 0x62c1, decode_62c1 s zca⟩,
   ⟨.small 0x12dd, decode_12dd s zca⟩,
   ⟨.small 0xfd16, decode_fd16 s zca⟩,
   ⟨.small 0xe182, decode_e182 s zca⟩,
   ⟨.small 0xe582, decode_e582 s zca⟩,
   ⟨.small 0xe982, decode_e982 s zca⟩,
   ⟨.small 0xed82, decode_ed82 s zca⟩,
   ⟨.small 0x428d, decode_428d s zca⟩,
   ⟨.small 0xf196, decode_f196 s zca⟩,
   ⟨.small 0x6299, decode_6299 s zca⟩,
   ⟨.full 0x1a828293, decode_1a828293 s cfi⟩,
   ⟨.small 0xf596, decode_f596 s zca⟩,
   ⟨.small 0x4289, decode_4289 s zca⟩,
   ⟨.small 0xf996, decode_f996 s zca⟩,
   ⟨.full 0x3349f563, decode_3349f563 s cfi⟩,
   ⟨.small 0x854e, decode_854e s zca⟩,
   ⟨.small 0x85d2, decode_85d2 s zca⟩,
   ⟨.full 0x04b57463, decode_04b57463 s cfi⟩,
   ⟨.small 0xe92a, decode_e92a s zca⟩,
   ⟨.full 0x40a586b3, decode_40a586b3 s cfi⟩,
   ⟨.small 0x4721, decode_4721 s zca⟩,
   ⟨.full 0x00d77363, decode_00d77363 s cfi⟩,
   ⟨.small 0x86ba, decode_86ba s zca⟩,
   ⟨.small 0xfcb6, decode_fcb6 s zca⟩,
   ⟨.small 0x1898, decode_1898 s zca⟩,
   ⟨.small 0x4781, decode_4781 s zca⟩,
   ⟨.full 0x00f50833, decode_00f50833 s cfi⟩,
   ⟨.full 0x00084803, decode_00084803 s cfi⟩,
   ⟨.full 0x00f708b3, decode_00f708b3 s cfi⟩,
   ⟨.full 0x01088023, decode_01088023 s cfi⟩,
   ⟨.small 0x0785, decode_0785 s zca⟩,
   ⟨.full 0xfed7e7e3, decode_fed7e7e3 s cfi⟩,
   ⟨.small 0x853a, decode_853a s zca⟩,
   ⟨.full 0x00870593, decode_00870593 s cfi⟩,
   ⟨.full 0x01070613, decode_01070613 s cfi⟩,
   ⟨.full 0xafefb0ef, decode_afefb0ef s cfi⟩,
   ⟨.small 0xe511, decode_e511 s zca⟩,
   ⟨.small 0x660a, decode_660a s zca⟩,
   ⟨.small 0x65aa, decode_65aa s zca⟩,
   ⟨.small 0x654a, decode_654a s zca⟩,
   ⟨.small 0x9532, decode_9532 s zca⟩,
   ⟨.small 0xa019, decode_a019 s zca⟩,
   ⟨.small 0x4501, decode_4501 s zca⟩,
   ⟨.small 0x4581, decode_4581 s zca⟩,
   ⟨.full 0x38050463, decode_38050463 s cfi⟩,
   ⟨.small 0x8b2e, decode_8b2e s zca⟩,
   ⟨.full 0xaaafb0ef, decode_aaafb0ef s cfi⟩,
   ⟨.full 0x32050a63, decode_32050a63 s cfi⟩,
   ⟨.small 0x8bae, decode_8bae s zca⟩,
   ⟨.full 0x40aa02b3, decode_40aa02b3 s cfi⟩,
   ⟨.full 0x3372e563, decode_3372e563 s cfi⟩,
   ⟨.full 0x01798c33, decode_01798c33 s cfi⟩,
   ⟨.small 0x42c1, decode_42c1 s zca⟩,
   ⟨.full 0x2762e463, decode_2762e463 s cfi⟩,
   ⟨.small 0x4285, decode_4285 s zca⟩,
   ⟨.full 0x016292b3, decode_016292b3 s cfi⟩,
   ⟨.full 0x005af333, decode_005af333 s cfi⟩,
   ⟨.full 0x30031863, decode_30031863 s cfi⟩,
   ⟨.full 0x005aeab3, decode_005aeab3 s cfi⟩,
   ⟨.full 0x100b0563, decode_100b0563 s cfi⟩,
   ⟨.full 0x145b0663, decode_145b0663 s cfi⟩,
   ⟨.small 0x42b1, decode_42b1 s zca⟩,
   ⟨.full 0x1a5b0163, decode_1a5b0163 s cfi⟩,
   ⟨.small 0x42b5, decode_42b5 s zca⟩,
   ⟨.small 0x42bd, decode_42bd s zca⟩,
   ⟨.full 0x1a5b0363, decode_1a5b0363 s cfi⟩,
   ⟨.full 0x1e5b0063, decode_1e5b0063 s cfi⟩,
   ⟨.small 0x85e2, decode_85e2 s zca⟩,
   ⟨.full 0xa0cfb0ef, decode_a0cfb0ef s cfi⟩,
   ⟨.full 0x29851b63, decode_29851b63 s cfi⟩,
   ⟨.full 0x005b1463, decode_005b1463 s cfi⟩,
   ⟨.small 0xf92e, decode_f92e s zca⟩,
   ⟨.small 0xaad1, decode_aad1 s zca⟩,
   ⟨.full 0x005b1863, decode_005b1863 s cfi⟩,
   ⟨.full 0x4b000293, decode_4b000293 s cfi⟩,
   ⟨.full 0x2655ef63, decode_2655ef63 s cfi⟩,
   ⟨.small 0xfd2e, decode_fd2e s zca⟩,
   ⟨.small 0xa2c9, decode_a2c9 s zca⟩,
   ⟨.small 0x4291, decode_4291 s zca⟩,
   ⟨.small 0xe1ae, decode_e1ae s zca⟩,
   ⟨.small 0xaa65, decode_aa65 s zca⟩,
   ⟨.small 0x4295, decode_4295 s zca⟩,
   ⟨.small 0xe5ae, decode_e5ae s zca⟩,
   ⟨.small 0xa27d, decode_a27d s zca⟩,
   ⟨.small 0x4299, decode_4299 s zca⟩,
   ⟨.small 0xe9ae, decode_e9ae s zca⟩,
   ⟨.small 0xa255, decode_a255 s zca⟩,
   ⟨.small 0x42a1, decode_42a1 s zca⟩,
   ⟨.small 0x12f2, decode_12f2 s zca⟩,
   ⟨.full 0x24b2e763, decode_24b2e763 s cfi⟩,
   ⟨.small 0xedae, decode_edae s zca⟩,
   ⟨.small 0xaa49, decode_aa49 s zca⟩,
   ⟨.small 0x42a5, decode_42a5 s zca⟩,
   ⟨.full 0x005b1763, decode_005b1763 s cfi⟩,
   ⟨.full 0x22b2ee63, decode_22b2ee63 s cfi⟩,
   ⟨.small 0xa249, decode_a249 s zca⟩,
   ⟨.small 0x42a9, decode_42a9 s zca⟩,
   ⟨.small 0x42d1, decode_42d1 s zca⟩,
   ⟨.full 0x22b2e763, decode_22b2e763 s cfi⟩,
   ⟨.small 0xf1ae, decode_f1ae s zca⟩,
   ⟨.small 0xaa8d, decode_aa8d s zca⟩,
   ⟨.small 0x42ad, decode_42ad s zca⟩,
   ⟨.full 0x005b1b63, decode_005b1b63 s cfi⟩,
   ⟨.small 0x6291, decode_6291 s zca⟩,
   ⟨.full 0x2055ff63, decode_2055ff63 s cfi⟩,
   ⟨.full 0x3e800293, decode_3e800293 s cfi⟩,
   ⟨.full 0x025585b3, decode_025585b3 s cfi mul zmmul⟩,
   ⟨.small 0xf5ae, decode_f5ae s zca⟩,
   ⟨.small 0xaaa9, decode_aaa9 s zca⟩,
   ⟨.small 0x42b9, decode_42b9 s zca⟩,
   ⟨.full 0x145b1b63, decode_145b1b63 s cfi⟩,
   ⟨.full 0x2055e363, decode_2055e363 s cfi⟩,
   ⟨.small 0xf9ae, decode_f9ae s zca⟩,
   ⟨.small 0xa2a9, decode_a2a9 s zca⟩,
   ⟨.full 0x0104b283, decode_0104b283 s cfi⟩,
   ⟨.full 0x1e029d63, decode_1e029d63 s cfi⟩,
   ⟨.full 0x1f72ea63, decode_1f72ea63 s cfi⟩,
   ⟨.small 0x1888, decode_1888 s zca⟩,
   ⟨.full 0x000b8c63, decode_000b8c63 s cfi⟩,
   ⟨.small 0x82ce, decode_82ce s zca⟩,
   ⟨.small 0x832a, decode_832a s zca⟩,
   ⟨.full 0x0002c383, decode_0002c383 s cfi⟩,
   ⟨.full 0x00730023, decode_00730023 s cfi⟩,
   ⟨.small 0x0285, decode_0285 s zca⟩,
   ⟨.small 0x0305, decode_0305 s zca⟩,
   ⟨.full 0xff829ae3, decode_ff829ae3 s cfi⟩,
   ⟨.small 0x4381, decode_4381 s zca⟩,
   ⟨.small 0xf15e, decode_f15e s zca⟩,
   ⟨.small 0x110c, decode_110c s zca⟩,
   ⟨.full 0x0e848613, decode_0e848613 s cfi⟩,
   ⟨.small 0x1134, decode_1134 s zca⟩,
   ⟨.full 0xd7dff0ef, decode_d7dff0ef s cfi⟩,
   ⟨.small 0xf882, decode_f882 s zca⟩,
   ⟨.small 0xfc82, decode_fc82 s zca⟩,
   ⟨.small 0xe102, decode_e102 s zca⟩,
   ⟨.small 0xe502, decode_e502 s zca⟩,
   ⟨.small 0x752a, decode_752a s zca⟩,
   ⟨.full 0x1a050e63, decode_1a050e63 s cfi⟩,
   ⟨.small 0xa209, decode_a209 s zca⟩,
   ⟨.full 0x1a029963, decode_1a029963 s cfi⟩,
   ⟨.full 0x1a5b9663, decode_1a5b9663 s cfi⟩,
   ⟨.small 0x19a8, decode_19a8 s zca⟩,
   ⟨.small 0x85ce, decode_85ce s zca⟩,
   ⟨.small 0x4641, decode_4641 s zca⟩,
   ⟨.small 0xf132, decode_f132 s zca⟩,
   ⟨.small 0x962a, decode_962a s zca⟩,
   ⟨.small 0xf532, decode_f532 s zca⟩,
   ⟨.full 0x00b56633, decode_00b56633 s cfi⟩,
   ⟨.small 0x8a1d, decode_8a1d s zca⟩,
   ⟨.small 0xe611, decode_e611 s zca⟩,
   ⟨.small 0x1110, decode_1110 s zca⟩,
   ⟨.full 0x925fa0ef, decode_925fa0ef s cfi⟩,
   ⟨.small 0xa805, decode_a805 s zca⟩,
   ⟨.small 0x760a, decode_760a s zca⟩,
   ⟨.full 0x00b566b3, decode_00b566b3 s cfi⟩,
   ⟨.small 0x8a9d, decode_8a9d s zca⟩,
   ⟨.small 0xea91, decode_ea91 s zca⟩,
   ⟨.full 0x00e66863, decode_00e66863 s cfi⟩,
   ⟨.small 0x619c, decode_619c s zca⟩,
   ⟨.small 0xe11c, decode_e11c s zca⟩,
   ⟨.small 0x0521, decode_0521 s zca⟩,
   ⟨.small 0x05a1, decode_05a1 s zca⟩,
   ⟨.small 0x1661, decode_1661 s zca⟩,
   ⟨.small 0xbfcd, decode_bfcd s zca⟩,
   ⟨.small 0xca09, decode_ca09 s zca⟩,
   ⟨.full 0x0005c783, decode_0005c783 s cfi⟩,
   ⟨.full 0x00f50023, decode_00f50023 s cfi⟩,
   ⟨.small 0x0505, decode_0505 s zca⟩,
   ⟨.small 0x0585, decode_0585 s zca⟩,
   ⟨.small 0x167d, decode_167d s zca⟩,
   ⟨.small 0xbfc5, decode_bfc5 s zca⟩,
   ⟨.small 0xa05d, decode_a05d s zca⟩,
   ⟨.full 0x140b9d63, decode_140b9d63 s cfi⟩,
   ⟨.small 0xa045, decode_a045 s zca⟩,
   ⟨.full 0x14029863, decode_14029863 s cfi⟩,
   ⟨.small 0xa859, decode_a859 s zca⟩,
   ⟨.full 0x1572e463, decode_1572e463 s cfi⟩,
   ⟨.full 0x10848613, decode_10848613 s cfi⟩,
   ⟨.full 0xcd1ff0ef, decode_cd1ff0ef s cfi⟩,
   ⟨.full 0x10050863, decode_10050863 s cfi⟩,
   ⟨.small 0xa899, decode_a899 s zca⟩,
   ⟨.full 0x10029363, decode_10029363 s cfi⟩,
   ⟨.full 0x0484b283, decode_0484b283 s cfi⟩,
   ⟨.small 0x4f85, decode_4f85 s zca⟩,
   ⟨.small 0x0fae, decode_0fae s zca⟩,
   ⟨.full 0x01f2f2b3, decode_01f2f2b3 s cfi⟩,
   ⟨.full 0x0e028b63, decode_0e028b63 s cfi⟩,
   ⟨.full 0x0f72e863, decode_0f72e863 s cfi⟩,
   ⟨.full 0x12848613, decode_12848613 s cfi⟩,
   ⟨.full 0xc79ff0ef, decode_c79ff0ef s cfi⟩,
   ⟨.small 0xcd45, decode_cd45 s zca⟩,
   ⟨.small 0x89e2, decode_89e2 s zca⟩,
   ⟨.small 0xb9e1, decode_b9e1 s zca⟩,
   ⟨.small 0x62a1, decode_62a1 s zca⟩,
   ⟨.full 0x005af2b3, decode_005af2b3 s cfi⟩,
   ⟨.full 0x0a028663, decode_0a028663 s cfi⟩,
   ⟨.full 0x02029363, decode_02029363 s cfi⟩,
   ⟨.full 0x001af293, decode_001af293 s cfi⟩,
   ⟨.full 0x08028e63, decode_08028e63 s cfi⟩,
   ⟨.full 0x00028763, decode_00028763 s cfi⟩,
   ⟨.full 0x08028163, decode_08028163 s cfi⟩,
   ⟨.full 0x7f848293, decode_7f848293 s cfi⟩,
   ⟨.small 0x734a, decode_734a s zca⟩,
   ⟨.full 0x0062b023, decode_0062b023 s cfi⟩,
   ⟨.small 0x736a, decode_736a s zca⟩,
   ⟨.full 0x0062b423, decode_0062b423 s cfi⟩,
   ⟨.small 0x630e, decode_630e s zca⟩,
   ⟨.full 0x0062b823, decode_0062b823 s cfi⟩,
   ⟨.small 0x632e, decode_632e s zca⟩,
   ⟨.full 0x0062bc23, decode_0062bc23 s cfi⟩,
   ⟨.small 0x634e, decode_634e s zca⟩,
   ⟨.full 0x0262b023, decode_0262b023 s cfi⟩,
   ⟨.small 0x636e, decode_636e s zca⟩,
   ⟨.full 0x0262b423, decode_0262b423 s cfi⟩,
   ⟨.small 0x730e, decode_730e s zca⟩,
   ⟨.full 0x0262b823, decode_0262b823 s cfi⟩,
   ⟨.small 0x732e, decode_732e s zca⟩,
   ⟨.full 0x0262bc23, decode_0262bc23 s cfi⟩,
   ⟨.small 0x734e, decode_734e s zca⟩,
   ⟨.full 0x0462b023, decode_0462b023 s cfi⟩,
   ⟨.full 0x004af293, decode_004af293 s cfi⟩,
   ⟨.full 0x00028f63, decode_00028f63 s cfi⟩,
   ⟨.small 0x72ee, decode_72ee s zca⟩,
   ⟨.small 0x6312, decode_6312 s zca⟩,
   ⟨.full 0x0854b823, decode_0854b823 s cfi⟩,
   ⟨.full 0x0864bc23, decode_0864bc23 s cfi⟩,
   ⟨.small 0x6fc1, decode_6fc1 s zca⟩,
   ⟨.full 0x01f2e2b3, decode_01f2e2b3 s cfi⟩,
   ⟨.full 0x0454b423, decode_0454b423 s cfi⟩,
   ⟨.full 0x7ff48f93, decode_7ff48f93 s cfi⟩,
   ⟨.full 0x009fb283, decode_009fb283 s cfi⟩,
   ⟨.full 0x041fb303, decode_041fb303 s cfi⟩,
   ⟨.full 0x00537363, decode_00537363 s cfi⟩,
   ⟨.small 0x8316, decode_8316 s zca⟩,
   ⟨.full 0x046fb0a3, decode_046fb0a3 s cfi⟩,
   ⟨.small 0xa011, decode_a011 s zca⟩,
   ⟨.small 0x4521, decode_4521 s zca⟩,
   ⟨.small 0x6082, decode_6082 s zca⟩,
   ⟨.small 0x6422, decode_6422 s zca⟩,
   ⟨.small 0x64c2, decode_64c2 s zca⟩,
   ⟨.small 0x6962, decode_6962 s zca⟩,
   ⟨.small 0x7982, decode_7982 s zca⟩,
   ⟨.small 0x7a22, decode_7a22 s zca⟩,
   ⟨.small 0x7ac2, decode_7ac2 s zca⟩,
   ⟨.small 0x7b62, decode_7b62 s zca⟩,
   ⟨.small 0x6b86, decode_6b86 s zca⟩,
   ⟨.small 0x6c26, decode_6c26 s zca⟩,
   ⟨.small 0x6cc6, decode_6cc6 s zca⟩,
   ⟨.small 0x6d66, decode_6d66 s zca⟩,
   ⟨.small 0x7d86, decode_7d86 s zca⟩,
   ⟨.small 0x6151, decode_6151 s zca⟩,
   ⟨.small 0x8082, decode_8082 s zca⟩]

private def covered (off : Nat) := decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
  off + 4 ≤ (fetchImage .linuxRV).length)

private theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

private theorem covered0 : ((rvSites.drop 0).take 55).all covered = true := by
  decide +kernel

private theorem covered1 : ((rvSites.drop 55).take 55).all covered = true := by
  decide +kernel

private theorem covered2 : ((rvSites.drop 110).take 55).all covered = true := by
  decide +kernel

private theorem covered3 : ((rvSites.drop 165).take 55).all covered = true := by
  decide +kernel

private theorem covered4 : ((rvSites.drop 220).take 55).all covered = true := by
  decide +kernel

private theorem covered5 : ((rvSites.drop 275).take 40).all covered = true := by
  decide +kernel

private theorem covered6 : ((rvSites.drop 315).take 40).all covered = true := by
  decide +kernel

private theorem covered7 : (rvSites.drop 355).all covered = true := by
  decide +kernel

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + 4 ≤ (fetchImage .linuxRV).length := by
  have test : rvSites.all covered = true :=
    joinChecks covered0 (joinChecks covered1 (joinChecks covered2 (joinChecks covered3 (joinChecks covered4 (joinChecks covered5 (joinChecks covered6 covered7))))))
  intro off h
  exact of_decide_eq_true (List.all_eq_true.mp test off h)

include zca cfi mul zmmul in
theorem decoded {off : Nat} (h : off ∈ rvSites) :
    Accepted s (encoding off) ∧ off % 2 = 0 ∧ off + 4 ≤ (fetchImage .linuxRV).length := by
  obtain ⟨mem,even,fit⟩ := coverage off h
  have table : (certified s zca cfi mul zmmul).map Subtype.val = dictionary := by rfl
  rw [← table] at mem
  obtain ⟨item,_,eq⟩ := List.mem_map.mp mem
  exact ⟨eq ▸ item.property, even, fit⟩

end Quic.TPRead.RISCV64
